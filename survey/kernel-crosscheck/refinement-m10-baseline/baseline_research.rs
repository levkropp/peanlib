//! Research-only fixed stock baseline binding/partition. Never a kernel checker.
#![forbid(unsafe_code)]
use super::{Canonical, ExactDecl, I, Local, R};
use crate::ndjson::{
    Export,
    restricted::{self, BoundExport, NamePart},
    write::{self, Num},
};
use slean_term::{
    decl::{ConstantInfo, DefinitionSafety, ExportDecl},
    *,
};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

// Immutable exact bytes, independently rebuilt from pinned stock Peanis and
// independently audited for every exported declaration; see M10 provenance.
// No public API accepts arbitrary caller-supplied baseline bytes.
const FIXED_BASELINE: &[u8] = include_bytes!("baseline_zero_add.ndjson");
const FIXED_TARGET: [&str; 2] = ["Examples", "zero_add"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockClass {
    /// Safe to defer re-checking *only under the separately established stock
    /// environment/canonical identity assumptions*. No implicit acceptance.
    StockMatched,
    /// Must be checked by the new sequential verifier.
    NewConstant,
    /// A new mutual inductive group; must be checked atomically by a verifier
    /// supporting this group, otherwise rejected. Never treated as trusted.
    NewInductive,
}
#[derive(Debug)]
pub struct PlanBlock {
    decl_index: usize,
    names: Vec<NameId>,
    external: Vec<NameId>,
    class: BlockClass,
}
impl PlanBlock {
    pub fn decl_index(&self) -> usize {
        self.decl_index
    }
    pub fn names(&self) -> &[NameId] {
        &self.names
    }
    pub fn dependencies(&self) -> &[NameId] {
        &self.external
    }
    pub fn class(&self) -> BlockClass {
        self.class
    }
}
pub struct BaselinePartition {
    bound: BoundExport,
    blocks: Vec<PlanBlock>,
}
impl BaselinePartition {
    pub fn export(&self) -> &Export {
        &self.bound.export
    }
    pub fn target(&self) -> NameId {
        self.bound.target
    }
    pub fn blocks(&self) -> &[PlanBlock] {
        &self.blocks
    }
}
struct AuditBlock {
    names: Vec<NameId>,
    external: Vec<NameId>,
    inductive: bool,
}
fn permitted(c: &ConstantInfo) -> bool {
    match c {
        ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Safe,
        ConstantInfo::Thm(_) => true,
        ConstantInfo::Induct(v) => !v.is_unsafe,
        ConstantInfo::Ctor(v) => !v.is_unsafe,
        ConstantInfo::Rec(v) => !v.is_unsafe,
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) | ConstantInfo::Opaque(_) => false,
    }
}
fn audit_order(bound: &BoundExport) -> R<Vec<AuditBlock>> {
    let t = &bound.export.store;
    let mut declared = HashSet::new();
    for block in &bound.export.decls {
        for c in block.constants() {
            if !permitted(&c) || !declared.insert(c.name()) {
                return Err("forbidden declaration kind or duplicate name".into());
            }
        }
    }
    if !declared.contains(&bound.target) {
        return Err("target absent".into());
    }
    // Check every allocated expression, including unused rows. Decoder has
    // independently validated exact row payload, flags, references, acyclic IDs.
    let mut allocated = HashSet::new();
    let mut bad = false;
    t.for_each_expr(|i, n| {
        allocated.insert(i);
        if n.has_mvar() || n.has_fvar() {
            bad = true
        }
        match t.expr_view(i) {
            ExprView::Const(n, _) | ExprView::Proj(n, _, _) if !declared.contains(&n) => bad = true,
            ExprView::MVar(_) | ExprView::FVar(_) | ExprView::Str(_) => bad = true,
            ExprView::MData(m, _) if !t.mdata(m).0.is_empty() => bad = true,
            _ => {}
        }
    });
    if bad {
        return Err("unbound or forbidden serialized expression".into());
    }
    let mut prefix = HashSet::new();
    let mut out = Vec::new();
    // Actual export declaration order; atomically publish one complete block.
    for block in &bound.export.decls {
        let inductive = matches!(block, ExportDecl::Inductive { .. });
        let constants = block.constants();
        let names = constants.iter().map(|c| c.name()).collect::<Vec<_>>();
        if names.is_empty() {
            return Err("empty declaration block".into());
        }
        let group = names.iter().copied().collect::<HashSet<_>>();
        let mut ext = HashSet::new();
        let mut todo = Vec::new();
        for c in &constants {
            let own_all = match c {
                ConstantInfo::Defn(d) => d.all.as_slice(),
                ConstantInfo::Thm(d) => d.all.as_slice(),
                _ => &[],
            };
            for &n in c.related().chain(own_all.iter()) {
                if group.contains(&n) {
                    continue;
                }
                if !prefix.contains(&n) {
                    return Err("downstream or missing related declaration".into());
                }
                ext.insert(n);
            }
            for e in c.exprs() {
                if !allocated.contains(&e) {
                    return Err("missing expression or proof root".into());
                }
                // All stock declaration roots are closed w.r.t. local de Bruijn scope.
                if t.expr(e).loose_bvar_range() != 0 {
                    return Err("open declaration expression root".into());
                }
                todo.push(e);
            }
        }
        let mut seen = HashSet::new();
        while let Some(e) = todo.pop() {
            if !allocated.contains(&e) {
                return Err("missing reachable expression".into());
            }
            if !seen.insert(e) {
                continue;
            }
            let v = t.expr_view(e);
            match v {
                ExprView::Const(n, _) | ExprView::Proj(n, _, _) => {
                    if group.contains(&n) {
                        // Ordinary constant self-cycles are forbidden. An inductive
                        // block's internal references may wait for the indivisible
                        // group verifier; no member is published independently.
                        if !inductive {
                            return Err("noninductive self dependency".into());
                        }
                    } else {
                        if !prefix.contains(&n) {
                            return Err("downstream or missing expression dependency".into());
                        }
                        ext.insert(n);
                    }
                }
                _ => {}
            }
            todo.extend(v.subterms().into_iter().flatten());
        }
        let mut external = ext.into_iter().collect::<Vec<_>>();
        external.sort_by_key(|n| n.0);
        prefix.extend(names.iter().copied());
        out.push(AuditBlock {
            names,
            external,
            inductive,
        });
    }
    if prefix != declared {
        return Err("incomplete declaration audit".into());
    }
    Ok(out)
}
fn exact_block(local: &mut Local<'_>, d: &ExportDecl) -> R<Arc<ExactDecl>> {
    let typed = d.clone().map(local)?;
    let mut writer_bytes = Vec::new();
    write::decl(&mut writer_bytes, &typed, |c| Num::Small(u64::from(*c)));
    Ok(Arc::new(ExactDecl {
        typed,
        writer_bytes,
    }))
}
type FixedManifest = HashMap<I, Arc<ExactDecl>>;
fn manifest_fixed(c: &mut Canonical) -> R<FixedManifest> {
    let target = FIXED_TARGET
        .iter()
        .map(|s| NamePart::Str((*s).into()))
        .collect::<Vec<_>>();
    let fixed = restricted::read_bound(FIXED_BASELINE, FIXED_BASELINE, &target)?;
    let audit = audit_order(&fixed)?;
    let mut local = Local::new(c, &fixed.export.store);
    let mut out = HashMap::new();
    for (a, d) in audit.iter().zip(fixed.export.decls.iter()) {
        let val = exact_block(&mut local, d)?;
        for &n in &a.names {
            let id = local.n(n)?;
            if out.insert(id, Arc::clone(&val)).is_some() {
                return Err("duplicate fixed baseline declaration".into());
            }
        }
    }
    // Exact fixed allowlist count independently audited by stock source.
    if out.len() != 338 {
        return Err("unexpected fixed baseline count".into());
    }
    Ok(out)
}
/// No baseline argument: the independently stock-audited baseline is fixed at
/// build time. Candidate expected bytes/structured target are separately bound
/// by M6. The candidate is NOT considered stock-checked by this procedure.
/// Returns an immutable classified plan and the exact same frozen candidate.
/// Future verifier must process each New block in order, publishing only on
/// proven successful verification. NewInductive is unsupported unless such a
/// group verifier is provided. Target never gets StockMatched.
pub fn partition_fixed(
    candidate: &[u8],
    expected: &[u8],
    target: &[NamePart],
) -> R<BaselinePartition> {
    let mut canonical = Canonical::default();
    let fixed = manifest_fixed(&mut canonical)?;
    let bound = restricted::read_bound(candidate, expected, target)?;
    let audit = audit_order(&bound)?;
    let mut local = Local::new(&mut canonical, &bound.export.store);
    let mut stock_prefix = HashSet::new();
    let mut blocks = Vec::new();
    for (di, (a, d)) in audit.into_iter().zip(bound.export.decls.iter()).enumerate() {
        let val = exact_block(&mut local, d)?;
        let mut matching = 0usize;
        for &n in &a.names {
            let id = local.n(n)?;
            if let Some(prior) = fixed.get(&id) {
                if *prior != val {
                    return Err("changed fixed stock declaration".into());
                }
                matching += 1;
            }
        }
        let target_here = a.names.contains(&bound.target);
        let class = if matching == a.names.len() && !target_here {
            // A stock-matched declaration must not depend on candidate-new
            // declarations (even if one is itself alpha-equal but the target).
            if !a.external.iter().all(|n| stock_prefix.contains(n)) {
                return Err("stock-matched dependency is not previously stock-matched".into());
            }
            stock_prefix.extend(a.names.iter().copied());
            BlockClass::StockMatched
        } else {
            if matching != 0 && !(target_here && a.names.len() == 1 && matching == 1) {
                return Err("mixed fixed/new declaration block".into());
            }
            if a.inductive {
                BlockClass::NewInductive
            } else {
                BlockClass::NewConstant
            }
        };
        blocks.push(PlanBlock {
            decl_index: di,
            names: a.names,
            external: a.external,
            class,
        });
    }
    if blocks.len() != bound.export.decls.len()
        || blocks
            .iter()
            .filter(|x| x.names.contains(&bound.target))
            .count()
            != 1
    {
        return Err("incomplete target partition".into());
    }
    Ok(BaselinePartition { bound, blocks })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn line(out: &mut Vec<u8>, f: impl FnOnce(&mut Vec<u8>)) {
        f(out);
        out.push(b'\n')
    }
    fn simple(name: &str, value_dep: Option<u64>, target_first: bool, axiom: bool) -> Vec<u8> {
        let mut v = vec![];
        line(&mut v, |o| {
            write::meta(o, "4.33.1", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6")
        });
        line(&mut v, |o| write::name_str(o, 1, 0, "target"));
        line(&mut v, |o| write::name_str(o, 2, 0, name));
        line(&mut v, |o| write::expr_sort(o, 0, 0));
        if let Some(n) = value_dep {
            line(&mut v, |o| write::expr_const(o, 1, n, &[]))
        }
        let target = format!(
            "{{\"thm\":{{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":{}}}}}\n",
            if value_dep.is_some() { 1 } else { 0 }
        );
        let other = if axiom {
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}\n"
        } else {
            "{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":0,\"value\":0}}\n"
        };
        if target_first {
            v.extend_from_slice(target.as_bytes());
            v.extend_from_slice(other.as_bytes())
        } else {
            v.extend_from_slice(other.as_bytes());
            v.extend_from_slice(target.as_bytes())
        }
        v
    }
    fn reject(v: &[u8], target: &[NamePart], message: &str) {
        let e = match partition_fixed(v, v, target) {
            Ok(_) => panic!("unexpected successful partition"),
            Err(e) => e,
        };
        assert!(e.contains(message), "expected {message:?}, got {e:?}");
    }
    #[test]
    fn candidate_order_and_fixed_identity() {
        let target = [NamePart::Str("target".into())];
        reject(
            &simple("Nat", None, false, false),
            &target,
            "changed fixed stock declaration",
        );
        reject(
            &simple("other", Some(1), false, false),
            &target,
            "noninductive self dependency",
        );
        reject(
            &simple("other", Some(2), true, false),
            &target,
            "downstream or missing expression dependency",
        );
        reject(
            &simple("other", None, false, true),
            &target,
            "forbidden declaration kind",
        );
        let p = partition_fixed(
            &simple("other", Some(2), false, false),
            &simple("other", Some(2), false, false),
            &target,
        )
        .unwrap();
        assert_eq!(p.blocks().len(), 2);
        assert!(
            p.blocks()
                .iter()
                .all(|b| b.class() == BlockClass::NewConstant)
        );
        assert_eq!(p.blocks()[1].dependencies(), p.blocks()[0].names());
        // A genuine baseline theorem may be the selected target, but it cannot
        // be marked stock-matched or let a later reused declaration depend on it.
        reject(
            FIXED_BASELINE,
            &[NamePart::Str("congrArg".into())],
            "stock-matched dependency is not previously stock-matched",
        );
        let p = partition_fixed(
            FIXED_BASELINE,
            FIXED_BASELINE,
            &[
                NamePart::Str("Examples".into()),
                NamePart::Str("zero_add".into()),
            ],
        )
        .unwrap();
        assert_eq!(
            p.blocks()
                .iter()
                .filter(|b| b.class() == BlockClass::NewConstant)
                .count(),
            1
        );
        assert!(
            p.blocks()
                .iter()
                .find(|b| b.names().contains(&p.target()))
                .is_some_and(|b| b.class() == BlockClass::NewConstant)
        );
        let mut bad = FIXED_BASELINE.to_vec();
        bad[0] ^= 1;
        assert!(
            partition_fixed(
                &bad,
                FIXED_BASELINE,
                &[
                    NamePart::Str("Examples".into()),
                    NamePart::Str("zero_add".into())
                ]
            )
            .is_err()
        );
    }
}
