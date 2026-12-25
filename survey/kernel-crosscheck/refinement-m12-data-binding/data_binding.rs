//! M12 research-only constructor-certificate projection from exact authenticated
//! Frozen declaration roots. No caller-controlled target or certificate ID.
#![forbid(unsafe_code)]
use super::{
    BaselinePartition, BlockClass, FixedBaselineSession, const_spine, exact_name, find_decl,
};
use crate::ndjson::restricted::NamePart;
use slean_term::{decl::ConstantInfo, *};
use std::collections::{HashMap, HashSet};

type R<T> = Result<T, String>;
const TAGS: [&[&str]; 31] = [
    &["Peanis", "Term", "var"],
    &["Peanis", "Term", "zero"],
    &["Peanis", "Term", "succ"],
    &["Peanis", "Term", "add"],
    &["Peanis", "Term", "mul"],
    &["Peanis", "Form", "bot"],
    &["Peanis", "Form", "eq"],
    &["Peanis", "Form", "mem"],
    &["Peanis", "Form", "imp"],
    &["Peanis", "Form", "allN"],
    &["Peanis", "Form", "allS"],
    &["Peanis", "Law", "refl"],
    &["Peanis", "Law", "injective"],
    &["Peanis", "Law", "nonzero"],
    &["Peanis", "Law", "addZero"],
    &["Peanis", "Law", "addSucc"],
    &["Peanis", "Law", "mulZero"],
    &["Peanis", "Law", "mulSucc"],
    &["Peanis", "Proof", "hole"],
    &["Peanis", "Proof", "hyp"],
    &["Peanis", "Proof", "law"],
    &["Peanis", "Proof", "intro"],
    &["Peanis", "Proof", "app"],
    &["Peanis", "Proof", "dne"],
    &["Peanis", "Proof", "genN"],
    &["Peanis", "Proof", "genS"],
    &["Peanis", "Proof", "specN"],
    &["Peanis", "Proof", "specS"],
    &["Peanis", "Proof", "subst"],
    &["Peanis", "Proof", "ind"],
    &["Peanis", "Proof", "comp"],
];
const TARGET: &[&str] = &["Replay", "verified"];
const FORM: &[&str] = &["Replay", "target"];
const CERT: &[&str] = &["Replay", "certificate"];

#[derive(Debug, Clone, Eq, PartialEq)]
enum Row {
    Nat(String),
    Const(usize),
    App(usize, usize),
}
/// Deliberately has no public fields or constructors. Only bound roots can
/// construct this typed constructor projection. The semantic checker consumes
/// the exact protocol from the same subprocess pipe, not a caller-supplied file.
pub struct BoundConstructorData {
    rows: Vec<Row>,
    target: usize,
    certificate: usize,
    target_frozen: ExprId,
    certificate_frozen: ExprId,
}
impl BoundConstructorData {
    pub fn node_count(&self) -> usize {
        self.rows.len()
    }
    pub fn target_frozen_id(&self) -> ExprId {
        self.target_frozen
    }
    pub fn certificate_frozen_id(&self) -> ExprId {
        self.certificate_frozen
    }
    /// Canonical compact transfer. Decimal literals only; no names, expressions,
    /// root IDs or payloads may be supplied by the caller.
    pub fn encode(&self) -> String {
        use std::fmt::Write;
        let mut s = String::new();
        writeln!(s, "M12-CONSTRUCTOR-1 {}", self.rows.len()).unwrap();
        for row in &self.rows {
            match row {
                Row::Nat(n) => writeln!(s, "N {n}").unwrap(),
                Row::Const(t) => writeln!(s, "C {t}").unwrap(),
                Row::App(f, a) => writeln!(s, "A {f} {a}").unwrap(),
            }
        }
        writeln!(s, "T {}", self.target).unwrap();
        writeln!(s, "P {}", self.certificate).unwrap();
        s
    }
}
fn exact_const(t: &Frozen, e: ExprId, parts: &[&str], stock: Option<&HashSet<NameId>>) -> bool {
    match t.expr_view(e) {
        ExprView::Const(n, ls) if t.levels(ls).is_empty() && exact_name(t, n, parts) => {
            stock.is_none_or(|s| s.contains(&n))
        }
        _ => false,
    }
}
fn checked_roots(part: &BaselinePartition) -> R<(ExprId, ExprId, HashSet<NameId>)> {
    let export = part.export();
    let t = &export.store;
    let mut stock = HashSet::new();
    let mut new = HashSet::new();
    for block in part.blocks() {
        if block.class() == BlockClass::StockMatched {
            stock.extend(block.names().iter().copied())
        } else {
            new.extend(block.names().iter().copied())
        }
    }
    let ConstantInfo::Thm(thm) = find_decl(export, TARGET)? else {
        return Err("selected declaration is not Replay.verified theorem".into());
    };
    if thm.cval.name != part.target()
        || !new.contains(&thm.cval.name)
        || !thm.cval.level_params.is_empty()
        || thm.all != [thm.cval.name]
    {
        return Err("unexpected selected theorem binding".into());
    }
    let ConstantInfo::Defn(goal) = find_decl(export, FORM)? else {
        return Err("missing exact Replay.target definition".into());
    };
    let ConstantInfo::Defn(cert) = find_decl(export, CERT)? else {
        return Err("missing exact Replay.certificate definition".into());
    };
    for d in [&goal, &cert] {
        if !new.contains(&d.cval.name)
            || !d.cval.level_params.is_empty()
            || d.all != [d.cval.name]
            || d.safety != slean_term::decl::DefinitionSafety::Safe
        {
            return Err("nonmonomorphic or unsafe candidate data declaration".into());
        }
    }
    if !exact_const(t, goal.cval.ty, &["Peanis", "Form"], Some(&stock))
        || !exact_const(t, cert.cval.ty, &["Peanis", "Proof"], Some(&stock))
    {
        return Err("candidate data root type differs from stock Form/Proof".into());
    }
    // Exact Bool coercion proposition: Eq.{1} Bool (accept pa target certificate) true.
    // No normalization, theorem-name-only acceptance, or type supplied by caller.
    let (head, ls, args) = const_spine(t, thm.cval.ty)?;
    if !stock.contains(&head)
        || !exact_name(t, head, &["Eq"])
        || args.len() != 3
        || t.levels(ls).len() != 1
        || t.level_view(t.levels(ls)[0]) != LevelView::Succ(LevelId::ZERO)
        || !exact_const(t, args[0], &["Bool"], Some(&stock))
        || !exact_const(t, args[2], &["Bool", "true"], Some(&stock))
    {
        return Err("selected theorem has wrong equality statement".into());
    }
    let (h, a_ls, a) = const_spine(t, args[1])?;
    if !stock.contains(&h)
        || !exact_name(t, h, &["Peanis", "accept"])
        || !t.levels(a_ls).is_empty()
        || a.len() != 3
        || !exact_const(t, a[0], &["Peanis", "Theory", "pa"], Some(&stock))
        || !exact_const(t, a[1], FORM, None)
        || !exact_const(t, a[2], CERT, None)
    {
        return Err("selected theorem is not exact PA accept of these declarations".into());
    }
    // Unique bound global names and exact constructor type checks above make
    // the actual definition values the ONLY permitted roots.
    Ok((goal.value, cert.value, stock))
}
fn project(t: &Frozen, roots: [ExprId; 2], stock: &HashSet<NameId>) -> R<BoundConstructorData> {
    let mut rows = Vec::new();
    let mut ids = HashMap::new();
    // Postorder DAG, independent from original serialized order; M6 checked
    // frozen views/IDs are exact and acyclic. Memoization preserves sharing.
    for root in roots {
        let mut walk = vec![(root, false)];
        while let Some((e, done)) = walk.pop() {
            if ids.contains_key(&e) {
                continue;
            }
            let v = t.expr_view(e);
            if !done {
                walk.push((e, true));
                match v {
                    ExprView::App(f, a) => walk.extend([(a, false), (f, false)]),
                    ExprView::Const(_, _) | ExprView::Nat(_) => {}
                    _ => return Err("unsupported expression in constructor root".into()),
                }
                continue;
            }
            let row = match v {
                ExprView::Nat(NatValue::Small(n)) => Row::Nat(n.to_string()),
                ExprView::Nat(NatValue::Big(n)) => Row::Nat(t.nat(n).to_string()),
                ExprView::Const(n, ls) => {
                    if !stock.contains(&n) || !t.levels(ls).is_empty() {
                        return Err("constructor not a monomorphic fixed stock declaration".into());
                    }
                    let tag = TAGS
                        .iter()
                        .position(|p| exact_name(t, n, p))
                        .ok_or("nonconstructor in data root")?;
                    Row::Const(tag)
                }
                ExprView::App(f, a) => Row::App(
                    *ids.get(&f).ok_or("missing projected function")?,
                    *ids.get(&a).ok_or("missing projected argument")?,
                ),
                _ => return Err("unsupported expression in constructor root".into()),
            };
            let at = rows.len();
            rows.push(row);
            if ids.insert(e, at).is_some() {
                return Err("duplicate projected row".into());
            }
        }
    }
    Ok(BoundConstructorData {
        rows,
        target: *ids.get(&roots[0]).ok_or("missing target projection")?,
        certificate: *ids.get(&roots[1]).ok_or("missing proof projection")?,
        target_frozen: roots[0],
        certificate_frozen: roots[1],
    })
}
/// Specialized verifier input binding: only Replay.verified exact statement.
/// The expected bytes must be externally authenticated to the intended task
/// outside this API. They are not declared authentic merely by being supplied.
/// The demo binary embeds its independently stock-authenticated expected file.
pub fn bind_verified_candidate(
    session: &FixedBaselineSession,
    candidate: &[u8],
    independently_authenticated_expected: &[u8],
) -> R<BoundConstructorData> {
    let target = TARGET
        .iter()
        .map(|s| NamePart::Str((*s).into()))
        .collect::<Vec<_>>();
    let part = session.partition(candidate, independently_authenticated_expected, &target)?;
    let (goal, proof, stock) = checked_roots(&part)?;
    project(&part.export().store, [goal, proof], &stock)
}

#[cfg(test)]
mod tests {
    use super::*;
    const EXPECTED: &[u8] = include_bytes!("../../examples/m12_expected_verified.ndjson");
    fn mutated(a: &str, b: &str) -> Vec<u8> {
        let s = std::str::from_utf8(EXPECTED).unwrap();
        assert!(s.contains(a));
        s.replace(a, b).into_bytes()
    }
    #[test]
    fn actual_bound_roots_and_statement_guards() {
        let s = FixedBaselineSession::expanded_replay().unwrap();
        let d = bind_verified_candidate(&s, EXPECTED, EXPECTED).unwrap();
        assert_eq!(d.node_count(), 21359);
        assert!(d.encode().ends_with("T 331\nP 21358\n"));
        let wrong_statement = mutated(
            r#""name":2243,"type":35323,"value":35379"#,
            r#""name":2243,"type":212,"value":35379"#,
        );
        assert!(bind_verified_candidate(&s, &wrong_statement, EXPECTED).is_err());
        // Synthetic negative using same mutated bytes to exercise exact statement
        // check independently of the fixture's authentication; NOT stock auth.
        let err = match bind_verified_candidate(&s, &wrong_statement, &wrong_statement) {
            Ok(_) => panic!("wrong theorem statement accepted"),
            Err(e) => e,
        };
        assert!(
            err.contains("selected theorem") || err.contains("constant head"),
            "{err}"
        );
        let wrong_type = mutated(
            r#""name":1869,"safety":"safe","type":212,"value":11102"#,
            r#""name":1869,"safety":"safe","type":453,"value":11102"#,
        );
        let err = match bind_verified_candidate(&s, &wrong_type, &wrong_type) {
            Ok(_) => panic!("wrong target definition type accepted"),
            Err(e) => e,
        };
        assert!(err.contains("root type"), "{err}");
        let non_constructor = mutated(
            r#""name":1870,"safety":"safe","type":453,"value":32113"#,
            r#""name":1870,"safety":"safe","type":453,"value":453"#,
        );
        let err = match bind_verified_candidate(&s, &non_constructor, &non_constructor) {
            Ok(_) => panic!("nonconstructor certificate accepted"),
            Err(e) => e,
        };
        assert!(err.contains("nonconstructor"), "{err}");
    }
}
