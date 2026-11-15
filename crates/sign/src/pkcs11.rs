//! Signing identities on PKCS #11 smart cards and USB tokens (OpenSC, Italian CIE/CNS/Aruba/Bit4id,
//! YubiKey PIV, SafeNet eToken, p11-kit, SoftHSM2, NSS softokn3).
//!
//! Private keys stay on the card or token; the PIN is passed only when signing (or entered on a
//! reader's hardware keypad when the token has `CKF_PROTECTED_AUTHENTICATION_PATH`).
//!
//! Certificates on a token that can't sign through PdfCraft (unsupported key algorithm or curve,
//! or a key usage / extended key usage that doesn't allow document signing, such as an
//! authentication-only or encryption-only slot on a national ID card) are reported in
//! [`Listing::unusable`] with the reason rather than left out silently.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use cryptoki::context::{CInitializeArgs, CInitializeFlags, Pkcs11};
use cryptoki::error::{Error, RvError};
use cryptoki::mechanism::Mechanism;
use cryptoki::object::{Attribute, AttributeType, KeyType, ObjectClass, ObjectHandle};
use cryptoki::session::{Session, UserType};
use cryptoki::slot::{Slot, TokenInfo};
use cryptoki::types::AuthPin;

use crate::keys::{DigestAlg, ExternalKey, PrivateKey, PublicKey, StoreKey};
use crate::{Certificate, DigitalId, SignError, x509};

/// Initialized PKCS #11 modules kept alive for the lifetime of the process, keyed by canonical
/// path. Calling `C_Finalize` (which `Pkcs11::finalize` does) tears down a module across the
/// whole process and invalidates any open sessions or second loads.
static MODULES: Mutex<BTreeMap<PathBuf, Pkcs11>> = Mutex::new(BTreeMap::new());

struct Pkcs11Key {
    module: PathBuf,
    slot: Slot,
    cert_id: Vec<u8>,
    cert_label: Vec<u8>,
    public: PublicKey,
    card_pin: Option<String>,
    signature_pin: Option<String>,
}

impl Drop for Pkcs11Key {
    fn drop(&mut self) {
        use zeroize::Zeroize as _;
        self.card_pin.zeroize();
        self.signature_pin.zeroize();
    }
}

enum SlotAttempt {
    Signed(Vec<u8>),
    Continue(Option<SignError>),
}

impl Pkcs11Key {
    fn pins(&self) -> (Option<&str>, Option<&str>) {
        (self.card_pin.as_deref().filter(|s| !s.is_empty()), self.signature_pin.as_deref().filter(|s| !s.is_empty()))
    }

    fn sign_in_slot(&self, ctx: &Pkcs11, slot: Slot, idx: usize, alg: DigestAlg, msg: &[u8]) -> Result<SlotAttempt, SignError> {
        let (card_pin, sig_pin) = self.pins();
        let token_info = match ctx.get_token_info(slot) {
            Ok(info) => info,
            Err(e) => {
                let err = (idx == 0)
                    .then(|| SignError::Crypto(format!("the smart card or token isn't available (is it connected?): {}", describe_error(&e))));
                return Ok(SlotAttempt::Continue(err));
            }
        };
        if !token_info.token_initialized() || is_trust_store_token(&token_info) {
            return Ok(SlotAttempt::Continue(None));
        }
        if token_info.user_pin_locked() {
            return Err(SignError::Crypto("the smart card or token's PIN is locked".into()));
        }
        if !token_info.protected_authentication_path() && card_pin.is_none() && sig_pin.is_none() {
            return Err(SignError::Crypto("the smart card or token requires a Signature PIN to sign".into()));
        }
        let session = match ctx.open_rw_session(slot).or_else(|_| ctx.open_ro_session(slot)) {
            Ok(s) => s,
            Err(e) => {
                let err =
                    (idx == 0).then(|| SignError::Crypto(format!("the smart card or token session couldn't be opened: {}", describe_error(&e))));
                return Ok(SlotAttempt::Continue(err));
            }
        };
        let is_qes_key = is_qualified_sig_label(&self.cert_label);
        if let Some(outcome) = login_card_pin(&session, &token_info, idx, card_pin, sig_pin) {
            return Ok(outcome);
        }
        let key_handle = match resolve_slot_key(self, &session, is_qes_key, idx, card_pin, sig_pin) {
            Ok(h) => h,
            Err(outcome) => return Ok(outcome),
        };
        // On dual-PIN CNS/QES middlewares, if `C_Login(CKU_CONTEXT_SPECIFIC)` is called after
        // `C_SignInit` with a PIN equal to the cached Card PIN, some drivers assume the caller
        // is replaying the Card PIN and spawn an external password dialog. Pre-authenticating
        // with `CKU_CONTEXT_SPECIFIC` before `C_SignInit` when both PINs are identical caches
        // the Signature PIN directly without any popup.
        let pre_authed_ctx = if is_qes_key
            && let (Some(cp), Some(sp)) = (card_pin, sig_pin)
            && cp == sp
        {
            let sig_auth = AuthPin::new(sp.to_string().into());
            if let Err(e) = login_session(&session, UserType::ContextSpecific, Some(&sig_auth)) {
                return Ok(SlotAttempt::Continue((matches!(e, SignError::WrongPassword) || idx == 0).then_some(e)));
            }
            true
        } else {
            false
        };
        let ctx_auth = if pre_authed_ctx { None } else { sig_pin.or(card_pin).map(|p| AuthPin::new(p.to_string().into())) };
        let sign_res = sign_with_key(&session, key_handle, &self.public, alg, msg, &token_info, ctx_auth.as_ref());
        if !is_qes_key {
            let _ = session.logout();
        }
        let raw = sign_res?;
        Ok(SlotAttempt::Signed(self.public.store_signature_der(&raw)?))
    }
}

/// Only log in with `CKU_USER` when `card_pin` (PIN Carta) is explicitly provided, or on a hardware
/// keypad (`CKF_PROTECTED_AUTHENTICATION_PATH`) with no software PINs. Never pass `sig_pin`
/// (`PIN Firma`) to `C_Login(CKU_USER)` upfront: on dual-PIN CNS/QES cards, `CKU_USER` verifies the
/// Card PIN while the qualified signature key verifies the Signature PIN via `CKU_CONTEXT_SPECIFIC`
/// after `C_SignInit`.
fn login_card_pin(session: &Session, token_info: &TokenInfo, idx: usize, card_pin: Option<&str>, sig_pin: Option<&str>) -> Option<SlotAttempt> {
    if let Some(cp) = card_pin {
        let card_auth = AuthPin::new(cp.to_string().into());
        if let Err(e) = login_session(session, UserType::User, Some(&card_auth)) {
            let _ = session.logout();
            return Some(SlotAttempt::Continue((matches!(e, SignError::WrongPassword) || idx == 0).then_some(e)));
        }
    } else if token_info.protected_authentication_path()
        && sig_pin.is_none()
        && let Err(e) = login_session(session, UserType::User, None)
    {
        let _ = session.logout();
        return Some(SlotAttempt::Continue((matches!(e, SignError::WrongPassword) || idx == 0).then_some(e)));
    }
    None
}

fn resolve_slot_key(
    key: &Pkcs11Key,
    session: &Session,
    is_qes_key: bool,
    idx: usize,
    card_pin: Option<&str>,
    sig_pin: Option<&str>,
) -> Result<ObjectHandle, SlotAttempt> {
    if let Some(h) = find_private_key(session, &key.cert_id, &key.cert_label, &key.public) {
        return Ok(h);
    }
    // Single-PIN tokens where the user only filled Signature PIN and the token hides key handles
    // until `CKU_USER` login. Never do this on dual-PIN CNS/QES keys, where `CKU_USER` verifies
    // the Card PIN and would consume a Card PIN retry if given the Signature PIN.
    if !is_qes_key
        && card_pin.is_none()
        && let Some(sp) = sig_pin
    {
        let sig_auth = AuthPin::new(sp.to_string().into());
        if let Err(e) = login_session(session, UserType::User, Some(&sig_auth)) {
            let _ = session.logout();
            return Err(SlotAttempt::Continue((matches!(e, SignError::WrongPassword) || idx == 0).then_some(e)));
        }
    }
    if let Some(h) = find_private_key(session, &key.cert_id, &key.cert_label, &key.public) {
        return Ok(h);
    }
    if !is_qes_key {
        let _ = session.logout();
    }
    let msg = if is_qes_key && card_pin.is_none() {
        "the smart card requires the Card PIN (PIN Carta) as well to unlock the private key"
    } else {
        "the private key wasn't found on the smart card or token (check the PIN)"
    };
    Err(SlotAttempt::Continue(Some(SignError::Crypto(msg.into()))))
}

impl ExternalKey for Pkcs11Key {
    fn sign(&self, alg: DigestAlg, msg: &[u8]) -> Result<Vec<u8>, SignError> {
        let ctx = load_module(&self.module)?;
        let mut candidate_slots = vec![self.slot];
        if let Ok(all_slots) = ctx.get_slots_with_token() {
            candidate_slots.extend(all_slots.into_iter().filter(|s| *s != self.slot));
        }
        let mut last_err = None;
        for (idx, slot) in candidate_slots.into_iter().enumerate() {
            match self.sign_in_slot(&ctx, slot, idx, alg, msg)? {
                SlotAttempt::Signed(sig) => return Ok(sig),
                SlotAttempt::Continue(err) => {
                    if let Some(e) = err {
                        last_err = Some(e);
                    }
                }
            }
        }
        Err(last_err.unwrap_or_else(|| SignError::Crypto("the smart card or token isn't available (is it connected?)".into())))
    }
}

/// A certificate on a PKCS #11 token that PdfCraft can't sign with, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unusable {
    /// The subject's common name (else organization, else the DN), or a placeholder when
    /// the certificate couldn't be read at all.
    pub subject: String,
    /// SHA-256 of the certificate as upper-case hex pairs (`Certificate::fingerprint`).
    pub fingerprint: String,
    /// Why it can't sign, as a clause that follows the name ("its private key is …").
    pub reason: String,
    /// The token holds no private key for it (for example a CA certificate stored on the card
    /// to build the chain). Not a problem with an identity, so the Sign dialog doesn't show these.
    pub no_private_key: bool,
}

/// The PKCS #11 signing identities and the certificates on the token that can't sign.
#[derive(Default)]
pub struct Listing {
    pub ids: Vec<DigitalId>,
    pub unusable: Vec<Unusable>,
}

/// The `pkcs11:<SHA-256 of the certificate DER>` reference kept for a token identity.
pub fn reference(certificate: &Certificate) -> String {
    let digest = DigestAlg::Sha256.digest(&[&certificate.raw]);
    format!("pkcs11:{}", digest.iter().map(|b| format!("{b:02x}")).collect::<String>())
}

/// Dedicated vendor PKCS #11 middleware paths across Linux/FreeBSD, macOS and Windows.
/// When any vendor middleware is installed on the machine, generic fallback proxies
/// (`opensc-pkcs11` and `p11-kit-proxy`) are skipped so they don't contend for the PC/SC reader
/// or expose duplicate OpenSC PIN/PUK slots.
const VENDOR_MODULES: &[&str] = &[
    // Linux: Italian CIE & CNS middlewares
    "/usr/local/lib/libcie-pkcs11.so",
    "/usr/lib/libcie-pkcs11.so",
    "/usr/lib/x86_64-linux-gnu/libcie-pkcs11.so",
    // Linux: Bit4id / Aruba / InfoCert CNS & token middlewares
    "/usr/lib/libbit4xpki.so",
    "/usr/local/lib/libbit4xpki.so",
    "/usr/lib/libbit4ipki.so",
    "/usr/lib/libbit4opki.so",
    // Linux: SafeNet / Thales eToken
    "/usr/lib/libeTPkcs11.so",
    "/usr/lib64/libeTPkcs11.so",
    "/usr/lib/libeToken.so",
    // Linux: CNS (Incrypto / Athena)
    "/usr/lib/libincrypto34.so",
    "/usr/lib/libASEP11.so",
    // Linux: YubiKey PIV
    "/usr/lib/x86_64-linux-gnu/libykcs11.so",
    "/usr/lib/aarch64-linux-gnu/libykcs11.so",
    "/usr/lib64/libykcs11.so",
    "/usr/lib/libykcs11.so",
    "/usr/local/lib/libykcs11.so",
    // macOS: CIE, Bit4id, SafeNet, YubiKey
    "/usr/local/lib/libcie-pkcs11.dylib",
    "/Applications/CIE Middleware.app/Contents/Resources/lib/libcie-pkcs11.dylib",
    "/Library/Bit4id/PKI Manager/lib/libbit4xpki.dylib",
    "/usr/local/lib/libbit4xpki.dylib",
    "/usr/local/lib/libbit4ipki.dylib",
    "/usr/local/lib/libbit4opki.dylib",
    "/usr/local/lib/libeTPkcs11.dylib",
    "/Library/Frameworks/eToken.framework/Versions/A/libeToken.dylib",
    "/opt/homebrew/lib/libykcs11.dylib",
    "/usr/local/lib/libykcs11.dylib",
    // Windows: CIE, Bit4id, SafeNet, CNS, YubiKey
    r"C:\Windows\System32\ciepki.dll",
    r"C:\Windows\System32\bit4xpki.dll",
    r"C:\Windows\System32\bit4ipki.dll",
    r"C:\Windows\System32\bit4opki.dll",
    r"C:\Windows\System32\eTPKCS11.dll",
    r"C:\Windows\System32\incryptoki2.dll",
    r"C:\Windows\System32\asepkcs.dll",
    r"C:\Program Files\Yubico\Yubico PIV Tool\bin\libykcs11.dll",
];

/// Generic fallback PKCS #11 modules used only when no dedicated vendor middleware is installed.
const FALLBACK_MODULES: &[&str] = &[
    // Linux & FreeBSD: OpenSC
    "/usr/lib/x86_64-linux-gnu/opensc-pkcs11.so",
    "/usr/lib/x86_64-linux-gnu/pkcs11/opensc-pkcs11.so",
    "/usr/lib/aarch64-linux-gnu/opensc-pkcs11.so",
    "/usr/lib64/opensc-pkcs11.so",
    "/usr/lib/opensc-pkcs11.so",
    "/usr/local/lib/opensc-pkcs11.so",
    // Linux: p11-kit proxy
    "/usr/lib/x86_64-linux-gnu/p11-kit-proxy.so",
    "/usr/lib/aarch64-linux-gnu/p11-kit-proxy.so",
    "/usr/lib64/p11-kit-proxy.so",
    "/usr/lib/p11-kit-proxy.so",
    "/usr/local/lib/p11-kit-proxy.so",
    // macOS: OpenSC
    "/Library/OpenSC/lib/opensc-pkcs11.so",
    "/opt/homebrew/lib/opensc-pkcs11.so",
    // Windows: OpenSC
    r"C:\Program Files\OpenSC Project\OpenSC\pkcs11\opensc-pkcs11.dll",
];

/// Installed PKCS #11 modules found in standard locations (or from `PDFCRAFT_PKCS11_MODULE`
/// when set), deduplicated by canonical path.
pub fn default_modules() -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Some(env_val) = std::env::var_os("PDFCRAFT_PKCS11_MODULE") {
        let s = env_val.to_string_lossy();
        if s.trim().is_empty() || s.trim().eq_ignore_ascii_case("none") {
            return out;
        }
        for part in s.split(',').map(str::trim).filter(|p| !p.is_empty()) {
            let p = Path::new(part);
            if p.is_file() {
                let canon = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
                if !out.contains(&canon) {
                    out.push(canon);
                }
            }
        }
        return out;
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    for dir in ["/usr/local/lib/pkcs11", "/usr/lib/pkcs11"] {
        let Ok(entries) = std::fs::read_dir(dir) else { continue };
        let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
        paths.sort();
        for p in paths {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("").to_ascii_lowercase();
            let is_so = name.ends_with(".so") || name.contains(".so.");
            let is_generic = name.contains("opensc") || name.contains("p11-kit") || name.contains("gnome-keyring") || name.contains("onepin");
            if is_so && !is_generic && p.is_file() {
                let canon = std::fs::canonicalize(&p).unwrap_or(p);
                if !out.contains(&canon) {
                    out.push(canon);
                }
            }
        }
    }
    for candidate in VENDOR_MODULES {
        let p = Path::new(candidate);
        if p.is_file() {
            let canon = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
            if !out.contains(&canon) {
                out.push(canon);
            }
        }
    }
    if !out.is_empty() {
        return out;
    }
    for candidate in FALLBACK_MODULES {
        let p = Path::new(candidate);
        if p.is_file() {
            let canon = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
            if !out.contains(&canon) {
                out.push(canon);
            }
        }
    }
    out
}

/// List a single PKCS #11 module library. Returns an error if `module` cannot be loaded or
/// initialized as a PKCS #11 library.
pub fn list_module(module: &Path) -> Result<Listing, SignError> {
    list_module_with_pin(module, None)
}

/// List a single PKCS #11 module library, optionally logging in with `card_pin` when a token
/// keeps its certificate objects private until `CKU_USER` login.
pub fn list_module_with_pin(module: &Path, card_pin: Option<&str>) -> Result<Listing, SignError> {
    let entries = module_entries(module, card_pin, None)?;
    Ok(Listing { ids: entries.ids, unusable: entries.unusable })
}

/// List PKCS #11 signing identities and unusable token certificates across `modules` (or
/// [`default_modules`] when `modules` is empty).
pub fn list(modules: &[PathBuf]) -> Result<Listing, SignError> {
    let entries = collect_entries(modules, None, None)?;
    Ok(Listing { ids: entries.ids, unusable: entries.unusable })
}

/// List usable RSA, P-256 and P-384 signing identities across `modules` (or [`default_modules`]
/// when `modules` is empty).
pub fn identities(modules: &[PathBuf]) -> Result<Vec<DigitalId>, SignError> {
    Ok(list(modules)?.ids)
}

/// Find a PKCS #11 signing identity by its `pkcs11:<sha256>` reference, SHA-256 hex fingerprint,
/// or subject common name, attaching `pin` for signing. Searches `modules` and, when not found
/// there, [`default_modules`].
pub fn find(reference_or_name: &str, pin: Option<&str>, modules: &[PathBuf]) -> Result<DigitalId, SignError> {
    find_with_pins(reference_or_name, pin, None, modules)
}

/// Find a PKCS #11 signing identity by its `pkcs11:<sha256>` reference, SHA-256 hex fingerprint,
/// or subject common name, attaching `card_pin` (PIN Carta) and optional `signature_pin`
/// (PIN Firma) for signing. Searches `modules` and, when not found there, [`default_modules`].
pub fn find_with_pins(
    reference_or_name: &str,
    card_pin: Option<&str>,
    signature_pin: Option<&str>,
    modules: &[PathBuf],
) -> Result<DigitalId, SignError> {
    let needle = reference_or_name.strip_prefix("pkcs11:").unwrap_or(reference_or_name).trim();
    let matches_id = |id: &DigitalId| {
        let full_ref = reference(&id.certificate);
        let hex = full_ref.strip_prefix("pkcs11:").unwrap_or(&full_ref);
        full_ref.eq_ignore_ascii_case(reference_or_name.trim())
            || (!needle.is_empty() && hex.eq_ignore_ascii_case(needle))
            || id.certificate.subject.common_name() == Some(needle)
            || id.certificate.display_name() == needle
    };
    let entries = collect_entries(modules, card_pin, signature_pin)?;
    if let Some(id) = entries.ids.into_iter().find(&matches_id) {
        return Ok(id);
    }
    if !modules.is_empty() {
        let fallback = collect_entries(&[], card_pin, signature_pin)?;
        if let Some(id) = fallback.ids.into_iter().find(&matches_id) {
            return Ok(id);
        }
    }
    Err(SignError::Crypto(format!("no PKCS #11 smart card or token identity {reference_or_name}")))
}

#[derive(Default)]
struct Entries {
    ids: Vec<DigitalId>,
    unusable: Vec<Unusable>,
}

fn collect_entries(modules: &[PathBuf], card_pin: Option<&str>, signature_pin: Option<&str>) -> Result<Entries, SignError> {
    let mut out = Entries::default();
    if !modules.is_empty() {
        for m in modules {
            let entries = module_entries(m, card_pin, signature_pin)?;
            merge_entries(&mut out, entries);
        }
        return Ok(out);
    }
    for m in default_modules() {
        if let Ok(entries) = module_entries(&m, card_pin, signature_pin) {
            merge_entries(&mut out, entries);
        }
    }
    Ok(out)
}

fn merge_entries(into: &mut Entries, from: Entries) {
    for id in from.ids {
        if !into.ids.iter().any(|existing| existing.certificate.raw == id.certificate.raw) {
            into.ids.push(id);
        }
    }
    for u in from.unusable {
        if !into.unusable.iter().any(|existing| existing.fingerprint == u.fingerprint) {
            into.unusable.push(u);
        }
    }
}

/// Load and initialize a PKCS #11 module once per process.
fn load_module(path: &Path) -> Result<Pkcs11, SignError> {
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let mut guard = MODULES.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(ctx) = guard.get(&canon) {
        return Ok(ctx.clone());
    }
    let ctx = Pkcs11::new(&canon)
        .map_err(|e| SignError::Crypto(format!("the PKCS #11 module {} couldn't be loaded: {}", path.display(), describe_error(&e))))?;
    match ctx.initialize(CInitializeArgs::new(CInitializeFlags::OS_LOCKING_OK)) {
        Ok(()) | Err(Error::Pkcs11(RvError::CryptokiAlreadyInitialized, _)) => {}
        Err(Error::Pkcs11(RvError::CantLock | RvError::NeedToCreateThreads, _)) => {
            match ctx.initialize(CInitializeArgs::new(CInitializeFlags::empty())) {
                Ok(()) | Err(Error::Pkcs11(RvError::CryptokiAlreadyInitialized, _)) => {}
                Err(e) => {
                    return Err(SignError::Crypto(format!("the PKCS #11 module {} couldn't be initialized: {}", path.display(), describe_error(&e))));
                }
            }
        }
        Err(e) => {
            return Err(SignError::Crypto(format!("the PKCS #11 module {} couldn't be initialized: {}", path.display(), describe_error(&e))));
        }
    }
    guard.insert(canon, ctx.clone());
    Ok(ctx)
}

/// Whether `token` is a system root store or virtual OS keyring rather than a signing card or token.
fn is_trust_store_token(token: &TokenInfo) -> bool {
    let model = token.model().trim();
    let label = token.label().trim();
    let mfr = token.manufacturer_id().trim();
    matches!(model, "p11-kit-trust" | "SGX-HSM-v2" | "Gnome2 Key Storage" | "Secret Service")
        || matches!(label, "System Trust" | "Default Trust" | "SGX-Biometric-Keyring" | "Secret Service" | "Gnome2 Key Storage")
        || mfr.eq_ignore_ascii_case("intel sgx")
}

fn is_cns_auth_label(label: &[u8]) -> bool {
    let Ok(s) = std::str::from_utf8(label) else { return false };
    let t = s.trim();
    t.eq_ignore_ascii_case("CNS0") || t.eq_ignore_ascii_case("Autenticazione") || t.eq_ignore_ascii_case("Authentication")
}

fn is_qualified_sig_label(label: &[u8]) -> bool {
    let Ok(s) = std::str::from_utf8(label) else { return false };
    let lower = s.trim().to_ascii_lowercase();
    lower.contains("firma") || lower.contains("sottoscrizione") || lower.contains("qes")
}

/// Metadata about a private key object visible on a slot.
struct SlotKeyInfo {
    id: Vec<u8>,
    label: Vec<u8>,
    key_type: Option<KeyType>,
    can_sign: Option<bool>,
    modulus: Vec<u8>,
    ec_point: Vec<u8>,
}

fn module_entries(module: &Path, card_pin: Option<&str>, signature_pin: Option<&str>) -> Result<Entries, SignError> {
    let ctx = load_module(module)?;
    let canon = std::fs::canonicalize(module).unwrap_or_else(|_| module.to_path_buf());
    let slots = ctx
        .get_slots_with_token()
        .map_err(|e| SignError::Crypto(format!("the PKCS #11 module {} couldn't list its slots: {}", module.display(), describe_error(&e))))?;
    let mut ids = Vec::new();
    let mut unusable = Vec::new();
    let login_pin = card_pin.filter(|s| !s.is_empty());
    for slot in slots {
        let Ok(token_info) = ctx.get_token_info(slot) else { continue };
        if !token_info.token_initialized() || is_trust_store_token(&token_info) {
            continue;
        }
        let Ok(session) = ctx.open_ro_session(slot) else { continue };
        let mut cert_handles = match session.find_objects(&[Attribute::Class(ObjectClass::CERTIFICATE)]) {
            Ok(h) => h,
            Err(_) => continue,
        };
        if cert_handles.is_empty()
            && let Some(p) = login_pin
        {
            let auth = AuthPin::new(p.to_string().into());
            let _ = login_session(&session, UserType::User, Some(&auth));
            cert_handles = session.find_objects(&[Attribute::Class(ObjectClass::CERTIFICATE)]).unwrap_or_default();
        }
        if cert_handles.is_empty() {
            continue;
        }
        let visible_keys = read_slot_keys(&session);
        // First pass: read and parse all certificates on the slot so `slot_pool` can build chains.
        let mut raw_certs = Vec::new();
        let mut slot_pool = Vec::new();
        for handle in cert_handles {
            let Ok(attrs) = session.get_attributes(handle, &[AttributeType::Value, AttributeType::Id, AttributeType::Label]) else {
                continue;
            };
            let mut der = Vec::new();
            let mut cert_id = Vec::new();
            let mut cert_label = Vec::new();
            for attr in attrs {
                match attr {
                    Attribute::Value(v) => der = v,
                    Attribute::Id(v) => cert_id = v,
                    Attribute::Label(v) => cert_label = v,
                    _ => {}
                }
            }
            if der.is_empty() {
                continue;
            }
            let fingerprint = DigestAlg::Sha256.digest(&[&der]).iter().map(|b| format!("{b:02X}")).collect::<Vec<_>>().join(" ");
            match Certificate::parse(&der) {
                Ok(cert) => {
                    slot_pool.push(cert.clone());
                    raw_certs.push((cert, cert_id, cert_label, fingerprint));
                }
                Err(e) => {
                    let subject = x509::subject_of(&der).map(|n| n.display_name()).unwrap_or_else(|| "(unreadable certificate)".to_string());
                    unusable.push(Unusable { subject, fingerprint, reason: format!("the certificate can't be read: {e}"), no_private_key: false });
                }
            }
        }
        // When a card slot exposes both a qualified signing certificate ("Firma Qualificata") and
        // a CNS card-authentication certificate ("CNS0"), skip the CNS authentication certificate
        // so document signing always uses the qualified signature key (`PIN Firma`).
        let slot_has_qualified_sig = raw_certs.iter().any(|(_, _, lbl, _)| is_qualified_sig_label(lbl));
        // Second pass: classify each parsed certificate as usable or unusable, and build its chain
        // from both the slot's own certificates and the OS trust store (smart cards often omit the
        // issuing CA certificate from the card slot itself).
        let mut chain_pool = slot_pool.clone();
        for c in x509::os_trusted_certificates() {
            if !chain_pool.iter().any(|existing| existing.raw == c.raw) {
                chain_pool.push(c);
            }
        }
        let mut slot_ids = Vec::new();
        for (certificate, cert_id, cert_label, fingerprint) in raw_certs {
            let mut skip = |subject: String, reason: String, no_private_key: bool| {
                unusable.push(Unusable { subject, fingerprint: fingerprint.clone(), reason, no_private_key });
            };
            if slot_has_qualified_sig && is_cns_auth_label(&cert_label) {
                skip(certificate.display_name(), "it is a card authentication certificate (CNS)".to_string(), true);
                continue;
            }
            let matched_key = match_slot_key(&visible_keys, &cert_id, &cert_label, &certificate.public_key);
            // Authority (CA) certificates are often stored alongside the user certificate on a
            // card to build the chain; without a matching private key on the slot they aren't
            // user identities. Most smart cards hide `CKO_PRIVATE_KEY` (`CKA_PRIVATE = TRUE`)
            // before `CKU_USER` login even when `CKF_LOGIN_REQUIRED` is left clear, so a
            // non-CA certificate is skipped only when the slot exposes private keys publicly
            // and none of them matches.
            let is_chain_ca = certificate.is_ca
                || (certificate.may_issue() && slot_pool.iter().any(|other| other.raw != certificate.raw && other.issuer == certificate.subject));
            if matched_key.is_none() && (is_chain_ca || !visible_keys.is_empty()) {
                skip(certificate.display_name(), "it has no private key on the token".to_string(), true);
                continue;
            }
            let Some(want) = certificate.public_key.store_signing_key() else {
                let what = certificate.public_key.describe();
                skip(certificate.display_name(), format!("its {what} key can't sign through PdfCraft yet (RSA, P-256 and P-384 only)"), false);
                continue;
            };
            if let Some(k) = matched_key
                && let Err(reason) = matches_slot_key(k, want)
            {
                skip(certificate.display_name(), reason, false);
                continue;
            }
            if let Some(reason) = certificate.signing_problem_clause() {
                skip(certificate.display_name(), reason, false);
                continue;
            }
            let chain: Vec<Certificate> =
                x509::build_chain(&certificate, &chain_pool, None).into_iter().filter(|c| c.raw != certificate.raw).cloned().collect();
            let public = certificate.public_key.clone();
            let key = PrivateKey::external(
                public.clone(),
                Arc::new(Pkcs11Key {
                    module: canon.clone(),
                    slot,
                    cert_id,
                    cert_label,
                    public,
                    card_pin: card_pin.map(str::to_string),
                    signature_pin: signature_pin.map(str::to_string),
                }),
            );
            let friendly_name = Some(certificate.display_name());
            slot_ids.push(DigitalId { key, certificate, chain, friendly_name });
        }
        ids.extend(slot_ids);
    }
    Ok(Entries { ids, unusable })
}

fn read_slot_keys(session: &Session) -> Vec<SlotKeyInfo> {
    let Ok(handles) = session.find_objects(&[Attribute::Class(ObjectClass::PRIVATE_KEY)]) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for handle in handles {
        let Ok(attrs) = session.get_attributes(
            handle,
            &[AttributeType::Id, AttributeType::Label, AttributeType::KeyType, AttributeType::Sign, AttributeType::Modulus, AttributeType::EcPoint],
        ) else {
            continue;
        };
        let mut info = SlotKeyInfo { id: Vec::new(), label: Vec::new(), key_type: None, can_sign: None, modulus: Vec::new(), ec_point: Vec::new() };
        for attr in attrs {
            match attr {
                Attribute::Id(v) => info.id = v,
                Attribute::Label(v) => info.label = v,
                Attribute::KeyType(kt) => info.key_type = Some(kt),
                Attribute::Sign(s) => info.can_sign = Some(s),
                Attribute::Modulus(m) => info.modulus = m,
                Attribute::EcPoint(p) => info.ec_point = p,
                _ => {}
            }
        }
        out.push(info);
    }
    out
}

fn strip_leading_zeros(bytes: &[u8]) -> &[u8] {
    let first_non_zero = bytes.iter().position(|b| *b != 0).unwrap_or(bytes.len());
    bytes.get(first_non_zero..).unwrap_or_default()
}

fn match_slot_key<'a>(keys: &'a [SlotKeyInfo], cert_id: &[u8], cert_label: &[u8], public: &PublicKey) -> Option<&'a SlotKeyInfo> {
    if !cert_id.is_empty()
        && let Some(k) = keys.iter().find(|k| k.id == cert_id)
    {
        return Some(k);
    }
    match public {
        PublicKey::Rsa { n, .. } => {
            let want_n = strip_leading_zeros(n);
            if !want_n.is_empty()
                && let Some(k) = keys.iter().find(|k| !k.modulus.is_empty() && strip_leading_zeros(&k.modulus) == want_n)
            {
                return Some(k);
            }
        }
        PublicKey::P256(p) | PublicKey::P384(p) => {
            if let Some(k) = keys.iter().find(|k| !k.ec_point.is_empty() && (k.ec_point == *p || k.ec_point.ends_with(p))) {
                return Some(k);
            }
        }
        _ => {}
    }
    if !cert_label.is_empty()
        && let Some(k) = keys.iter().find(|k| k.label == cert_label)
    {
        return Some(k);
    }
    None
}

fn matches_slot_key(key: &SlotKeyInfo, want: StoreKey) -> Result<(), String> {
    if key.can_sign == Some(false) {
        return Err("its private key on the token does not allow signing (CKA_SIGN is false)".into());
    }
    if let Some(actual) = key.key_type {
        let expected = match want {
            StoreKey::Rsa => KeyType::RSA,
            StoreKey::Ecdsa(_) => KeyType::EC,
        };
        if actual != expected {
            let name = |kt: KeyType| match kt {
                KeyType::RSA => "an RSA".to_string(),
                KeyType::EC => "an ECDSA".to_string(),
                other => format!("a {other}"),
            };
            return Err(format!("its certificate holds {} key but the token's private key is {} key", name(expected), name(actual)));
        }
    }
    Ok(())
}

fn find_private_key(session: &Session, cert_id: &[u8], cert_label: &[u8], public: &PublicKey) -> Option<ObjectHandle> {
    let want_key_type = match public.store_signing_key() {
        Some(StoreKey::Rsa) => Some(KeyType::RSA),
        Some(StoreKey::Ecdsa(_)) => Some(KeyType::EC),
        None => None,
    };
    if !cert_id.is_empty() {
        let mut template = vec![Attribute::Class(ObjectClass::PRIVATE_KEY), Attribute::Id(cert_id.to_vec())];
        if let Some(kt) = want_key_type {
            template.push(Attribute::KeyType(kt));
        }
        if let Ok(handles) = session.find_objects(&template)
            && let Some(&h) = handles.first()
        {
            return Some(h);
        }
        if let Ok(handles) = session.find_objects(&[Attribute::Class(ObjectClass::PRIVATE_KEY), Attribute::Id(cert_id.to_vec())])
            && let Some(&h) = handles.first()
        {
            return Some(h);
        }
    }
    let handles = session.find_objects(&[Attribute::Class(ObjectClass::PRIVATE_KEY)]).unwrap_or_default();
    if !cert_id.is_empty() {
        for &handle in &handles {
            if let Ok(attrs) = session.get_attributes(handle, &[AttributeType::Id])
                && attrs.iter().any(|a| matches!(a, Attribute::Id(id) if id == cert_id))
            {
                return Some(handle);
            }
        }
    }
    for &handle in &handles {
        let Ok(attrs) = session.get_attributes(handle, &[AttributeType::Modulus, AttributeType::EcPoint]) else {
            continue;
        };
        for attr in attrs {
            match (attr, public) {
                (Attribute::Modulus(m), PublicKey::Rsa { n, .. }) if !m.is_empty() && strip_leading_zeros(&m) == strip_leading_zeros(n) => {
                    return Some(handle);
                }
                (Attribute::EcPoint(ec), PublicKey::P256(p) | PublicKey::P384(p)) if !ec.is_empty() && (ec == *p || ec.ends_with(p)) => {
                    return Some(handle);
                }
                _ => {}
            }
        }
    }
    if !cert_label.is_empty() {
        for &handle in &handles {
            if let Ok(attrs) = session.get_attributes(handle, &[AttributeType::Label])
                && attrs.iter().any(|a| matches!(a, Attribute::Label(lbl) if lbl == cert_label))
            {
                return Some(handle);
            }
        }
    }
    if handles.len() == 1 {
        return handles.first().copied();
    }
    None
}

fn login_session(session: &Session, user_type: UserType, pin: Option<&AuthPin>) -> Result<(), SignError> {
    match session.login(user_type, pin) {
        Ok(()) | Err(Error::Pkcs11(RvError::UserAlreadyLoggedIn | RvError::UserAnotherAlreadyLoggedIn | RvError::UserTypeInvalid, _)) => Ok(()),
        Err(Error::Pkcs11(RvError::PinIncorrect | RvError::PinInvalid | RvError::PinLenRange, _)) => Err(SignError::WrongPassword),
        Err(Error::Pkcs11(RvError::PinLocked, _)) => Err(SignError::Crypto("the smart card or token's PIN is locked".into())),
        Err(Error::Pkcs11(RvError::PinExpired, _)) => Err(SignError::Crypto("the smart card or token's PIN has expired".into())),
        Err(Error::Pkcs11(RvError::FunctionCanceled | RvError::Cancel | RvError::FunctionRejected, _)) => {
            Err(SignError::Crypto("the smart card or token didn't sign (PIN entry was cancelled)".into()))
        }
        Err(e) => Err(SignError::Crypto(format!("couldn't log in to the smart card or token: {}", describe_error(&e)))),
    }
}

fn sign_with_key(
    session: &Session,
    key: ObjectHandle,
    public: &PublicKey,
    alg: DigestAlg,
    msg: &[u8],
    token_info: &TokenInfo,
    pin: Option<&AuthPin>,
) -> Result<Vec<u8>, SignError> {
    let digest = alg.digest(&[msg]);
    let (primary_mech, primary_input, fallback_mech) = match public {
        PublicKey::Rsa { .. } => {
            let digest_info = digest_info(alg, &digest);
            let fallback = match alg {
                DigestAlg::Sha384 => Mechanism::Sha384RsaPkcs,
                DigestAlg::Sha512 => Mechanism::Sha512RsaPkcs,
                _ => Mechanism::Sha256RsaPkcs,
            };
            (Mechanism::RsaPkcs, digest_info, fallback)
        }
        PublicKey::P256(_) | PublicKey::P384(_) => {
            let fallback = match alg {
                DigestAlg::Sha384 => Mechanism::EcdsaSha384,
                DigestAlg::Sha512 => Mechanism::EcdsaSha512,
                _ => Mechanism::EcdsaSha256,
            };
            (Mechanism::Ecdsa, digest, fallback)
        }
        _ => return Err(SignError::Unsupported(format!("signing with {} keys", public.describe()))),
    };
    match sign_attempt(session, &primary_mech, key, &primary_input, token_info, pin) {
        Ok(sig) => Ok(sig),
        Err(Error::Pkcs11(RvError::MechanismInvalid | RvError::FunctionNotSupported | RvError::KeyTypeInconsistent, _)) => {
            sign_attempt(session, &fallback_mech, key, msg, token_info, pin).map_err(|e| map_sign_error(&e))
        }
        Err(e) => Err(map_sign_error(&e)),
    }
}

fn digest_info(alg: DigestAlg, digest: &[u8]) -> Vec<u8> {
    let id = crate::der::algorithm(alg.oid(), Some(&crate::der::null()));
    crate::der::seq(&[&id, &crate::der::octets(digest)])
}

fn sign_attempt(
    session: &Session,
    mech: &Mechanism<'_>,
    key: ObjectHandle,
    data: &[u8],
    token_info: &TokenInfo,
    pin: Option<&AuthPin>,
) -> Result<Vec<u8>, Error> {
    // Always initialize the signature operation (`C_SignInit`) and perform context-specific
    // authentication (`C_Login(CKU_CONTEXT_SPECIFIC, SignaturePIN)`) BEFORE calling `C_SignFinal`
    // or `C_Sign`. On dual-PIN CNS/QES middlewares, calling `C_Sign` without first passing the
    // Signature PIN through `C_Login(CKU_CONTEXT_SPECIFIC)` after `C_SignInit` can cause the
    // middleware to spawn an external password dialog instead of returning `CKR_USER_NOT_LOGGED_IN`.
    let ctx_pin = if token_info.protected_authentication_path() && pin.is_none() { None } else { pin };
    session.sign_init(mech, key)?;
    if (ctx_pin.is_some() || token_info.protected_authentication_path())
        && let Err(
            e @ Error::Pkcs11(
                RvError::PinIncorrect
                | RvError::PinInvalid
                | RvError::PinLenRange
                | RvError::PinLocked
                | RvError::PinExpired
                | RvError::FunctionCanceled
                | RvError::Cancel
                | RvError::FunctionRejected,
                _,
            ),
        ) = session.login(UserType::ContextSpecific, ctx_pin)
    {
        return Err(e);
    }
    match session.sign_update(data) {
        Ok(()) => session.sign_final(),
        Err(Error::Pkcs11(RvError::FunctionNotSupported | RvError::OperationNotInitialized, _)) => {
            // Fallback for tokens that only implement single-part `C_Sign` (`session.sign` calls
            // `C_SignInit` + `C_Sign` internally, so re-authenticate if `UserNotLoggedIn` is returned).
            match session.sign(mech, key, data) {
                Ok(sig) => Ok(sig),
                Err(Error::Pkcs11(RvError::UserNotLoggedIn, _)) => {
                    session.login(UserType::ContextSpecific, ctx_pin)?;
                    session.sign(mech, key, data)
                }
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(e),
    }
}

fn map_sign_error(e: &Error) -> SignError {
    match e {
        Error::Pkcs11(RvError::PinIncorrect | RvError::PinInvalid | RvError::PinLenRange, _) => SignError::WrongPassword,
        Error::Pkcs11(RvError::PinLocked, _) => SignError::Crypto("the smart card or token's PIN is locked".into()),
        Error::Pkcs11(RvError::UserNotLoggedIn, _) => SignError::Crypto("the smart card or token requires a PIN to sign".into()),
        Error::Pkcs11(RvError::FunctionCanceled | RvError::Cancel | RvError::FunctionRejected, _) => {
            SignError::Crypto("the smart card or token didn't sign (key use may have been cancelled)".into())
        }
        other => SignError::Crypto(format!("the smart card or token didn't sign: {}", describe_error(other))),
    }
}

/// Explain a `cryptoki::Error` in plain terms.
fn describe_error(e: &Error) -> String {
    match e {
        Error::LibraryLoading(err) => err.to_string(),
        Error::MissingSymbol(sym) => format!("not a PKCS #11 library (missing {sym})"),
        Error::Pkcs11(rv, func) => {
            let meaning = match rv {
                RvError::TokenNotPresent | RvError::DeviceRemoved => "the smart card or token is not inserted",
                RvError::TokenNotRecognized => "the smart card or token in the reader is not recognized",
                RvError::DeviceError => "a hardware error occurred on the smart card or token",
                RvError::PinIncorrect => "the PIN is incorrect",
                RvError::PinLocked => "the PIN is locked",
                RvError::PinExpired => "the PIN has expired",
                RvError::UserNotLoggedIn => "authentication (PIN) is required",
                RvError::FunctionCanceled | RvError::Cancel | RvError::FunctionRejected => "the operation was cancelled",
                RvError::KeyFunctionNotPermitted => "the key on the token does not permit signing",
                RvError::MechanismInvalid => "the token does not support the required signing mechanism",
                _ => return format!("{rv:?} in {func}"),
            };
            format!("{meaning} ({rv:?})")
        }
        other => other.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::der::Time;
    use crate::x509::Name;

    #[test]
    fn reference_uses_lowercase_sha256_prefix() {
        let key = PrivateKey::generate_p256().unwrap();
        let cert = Certificate::self_signed(&Name::build("Mario Rossi", "", "", "", "IT"), &key, Time::from_unix(0), 1, &[1]).unwrap();
        let r = reference(&cert);
        assert!(r.starts_with("pkcs11:"), "{r}");
        assert_eq!(r.len(), "pkcs11:".len() + 64);
        assert!(r["pkcs11:".len()..].chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
    }

    #[test]
    fn missing_or_non_pkcs11_module_returns_clear_error() {
        let err = list_module(Path::new("/nonexistent/pkcs11-module-does-not-exist.so")).err().expect("missing module fails");
        assert!(err.to_string().contains("couldn't be loaded"), "{err}");
    }

    #[test]
    fn pkcs11_errors_are_explained_clearly() {
        use cryptoki::context::Function;
        assert_eq!(
            describe_error(&Error::Pkcs11(RvError::TokenNotPresent, Function::OpenSession)),
            "the smart card or token is not inserted (TokenNotPresent)"
        );
        assert_eq!(describe_error(&Error::Pkcs11(RvError::PinLocked, Function::Login)), "the PIN is locked (PinLocked)");
        assert_eq!(describe_error(&Error::MissingSymbol("C_GetFunctionList")), "not a PKCS #11 library (missing C_GetFunctionList)");
        assert!(matches!(map_sign_error(&Error::Pkcs11(RvError::PinIncorrect, Function::Login)), SignError::WrongPassword));
    }

    #[test]
    fn slot_key_matching_checks_id_modulus_and_key_type() {
        let rsa_key = SlotKeyInfo {
            id: vec![0x01, 0x02],
            label: b"CNS Sign".to_vec(),
            key_type: Some(KeyType::RSA),
            can_sign: Some(true),
            modulus: vec![0x00, 0xAA, 0xBB],
            ec_point: Vec::new(),
        };
        assert!(matches_slot_key(&rsa_key, StoreKey::Rsa).is_ok());
        assert!(
            matches_slot_key(&rsa_key, StoreKey::Ecdsa(256))
                .unwrap_err()
                .contains("its certificate holds an ECDSA key but the token's private key is an RSA key")
        );
        let no_sign = SlotKeyInfo { can_sign: Some(false), ..rsa_key };
        assert!(matches_slot_key(&no_sign, StoreKey::Rsa).unwrap_err().contains("CKA_SIGN is false"));
    }
}
