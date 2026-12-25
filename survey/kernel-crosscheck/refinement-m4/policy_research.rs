//! Restricted serialized closure research prototype.
#![forbid(unsafe_code)]
// A restricted experimental serialized-input policy. Never use this alone as a proof of the kernel.
use slean_olean::ndjson::{self, Export};
use slean_term::decl::{ConstantInfo, DefinitionSafety};
use slean_term::{ExprView, Terms};
use std::collections::HashSet;

fn allowed(c: &ConstantInfo) -> bool {
    match c {
        ConstantInfo::Defn(d) => d.safety == DefinitionSafety::Safe,
        ConstantInfo::Thm(_) => true,
        ConstantInfo::Induct(d) => !d.is_unsafe,
        ConstantInfo::Ctor(d) => !d.is_unsafe,
        ConstantInfo::Rec(d) => !d.is_unsafe,
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) | ConstantInfo::Opaque(_) => false,
    }
}

fn strict_policy(export: &Export, target: &str) -> Result<(), String> {
    let mut names = HashSet::new();
    let mut target_seen = false;
    let mut constants = Vec::new();
    for d in &export.decls {
        for c in d.constants() {
            if !allowed(&c) || !names.insert(c.name()) {
                return Err("forbidden declaration kind or duplicate name".into());
            }
            if export.store.name_to_string(c.name()) == target {
                if target_seen || !matches!(c, ConstantInfo::Thm(_)) {
                    return Err("target is ambiguous or not a theorem".into());
                }
                target_seen = true;
            }
            constants.push(c);
        }
    }
    if !target_seen {
        return Err("requested theorem absent".into());
    }

    // Audit *all* supplied constants, not just a name selected with --only.
    let mut todo = Vec::new();
    for c in &constants {
        if c.related().any(|n| !names.contains(n)) {
            return Err("missing related inductive declaration".into());
        }
        let block = match c {
            ConstantInfo::Defn(d) => d.all.as_slice(),
            ConstantInfo::Thm(t) => t.all.as_slice(),
            _ => &[],
        };
        if block.iter().any(|n| !names.contains(n)) {
            return Err("missing mutual-block member".into());
        }
        todo.extend(c.exprs());
    }
    // for_each_expr enumerates allocated non-hole expression rows. No direct lookup until membership.
    let mut allocated = HashSet::new();
    export.store.for_each_expr(|id, _| { allocated.insert(id); });
    let mut seen = HashSet::new();
    while let Some(e) = todo.pop() {
        if !allocated.contains(&e) {
            return Err("missing expression or proof".into());
        }
        if !seen.insert(e) {
            continue;
        }
        let node = export.store.expr(e);
        if node.has_mvar() || node.has_fvar() {
            return Err("metavariable or free variable".into());
        }
        let v = export.store.expr_view(e);
        match v {
            ExprView::Const(n, _) | ExprView::Proj(n, _, _) if !names.contains(&n) => {
                return Err("missing referenced constant".into());
            }
            ExprView::MVar(_) | ExprView::FVar(_) | ExprView::Str(_) => {
                return Err("outside the restricted expression fragment".into());
            }
            _ => {}
        }
        todo.extend(v.subterms().into_iter().flatten());
    }
    Ok(())
}

/// The caller must authenticate the expected bytes out of band (stock-exported target manifest).
/// Compare full bytes before decoding the SAME memory slice; no hash collision/TOCTOU assumption.
/// No --only, read-only, olean loader, external theorem source or caller-selected options.
pub fn check_bound_export(candidate: &[u8], expected: &[u8], target: &str) -> Result<(), String> {
    if candidate != expected {
        return Err("export bytes differ from expected".into());
    }
    let export = ndjson::read_bytes(candidate, 1).map_err(|e| e.to_string())?;
    strict_policy(&export, target)?;
    let options = crate::CheckOptions {
        threads: 1,
        only: None,
        keep_going: false,
        theorem_values: None,
        ..crate::CheckOptions::default()
    };
    let report = crate::nbe::check_export_nbe(&export.store, &export.decls, &options);
    if report.result.is_err() || !report.errors.is_empty() {
        return Err("full kernel check failed or declined".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = r#"{"meta":{}}
{"in":1,"str":{"pre":0,"str":"identity"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}
{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}
{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}
{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
"#;
    #[test]
    fn rejects_mismatched_bytes_missing_target_and_axiom() {
        let good = GOOD.as_bytes();
        check_bound_export(good, good, "identity").expect("valid identity proof");
        assert_eq!(check_bound_export(good, b"not same", "identity").unwrap_err(), "export bytes differ from expected");
        assert_eq!(check_bound_export(good, good, "absent").unwrap_err(), "requested theorem absent");
        let extra = format!("{}{}\n",GOOD,r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#);
        // Even completely unrelated axiom in an authenticated export is refused.
        assert_eq!(check_bound_export(extra.as_bytes(),extra.as_bytes(),"identity").unwrap_err(), "forbidden declaration kind or duplicate name");
        let missing_block = GOOD.replace(r#""all":[1]"#, r#""all":[1,2]"#);
        assert_eq!(check_bound_export(missing_block.as_bytes(),missing_block.as_bytes(),"identity").unwrap_err(), "missing mutual-block member");
        let missing_ref = GOOD.replace(r#"{"thm":"#, &format!("{}\n{}", r#"{"const":{"name":2,"us":[]},"ie":7}"#,r#"{"thm":"#)).replace(r#""value":6"#,r#""value":7"#);
        assert_eq!(check_bound_export(missing_ref.as_bytes(),missing_ref.as_bytes(),"identity").unwrap_err(), "missing referenced constant");
        // Same authenticated bytes, wrong proof term: the full checker must reject.
        let wrong=GOOD.replace(r#""value":6"#,r#""value":4"#);
        assert_eq!(check_bound_export(wrong.as_bytes(),wrong.as_bytes(),"identity").unwrap_err(), "full kernel check failed or declined");
    }
}