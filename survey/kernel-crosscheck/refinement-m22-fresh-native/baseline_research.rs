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
// Independent stock target-only proposition authority. This exact export
// contains the definition AuthorizedPAFresh.statement and its stock proof
// of exact formula identity, never the candidate theorem or certificate.
const DIRECT_TARGET_AUTH: &[u8] = include_bytes!("direct_target_authority.ndjson");

const FIXED_TARGET: [&str; 2] = ["Examples", "zero_add"];
const REPLAY_CORE: &[u8] = include_bytes!("baseline_replay_core.ndjson");
const REPLAY_CORE_TARGET: [&str; 3] = ["Peanis", "ReplayBlock", "link"];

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
fn manifest_one(
    c: &mut Canonical,
    bytes: &[u8],
    target_names: &[&str],
    expected_count: usize,
) -> R<FixedManifest> {
    let target = target_names
        .iter()
        .map(|s| NamePart::Str((*s).into()))
        .collect::<Vec<_>>();
    let fixed = restricted::read_bound(bytes, bytes, &target)?;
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
    if out.len() != expected_count {
        return Err("unexpected fixed baseline count".into());
    }
    Ok(out)
}
/// Private immutable stock baseline data, built once and clone-on-candidate.
/// Only these two compile-time stock artifact choices exist; no arbitrary bytes.
pub struct FixedBaselineSession {
    canonical: Canonical,
    fixed: FixedManifest,
    rule_sources: Vec<RuleSource>,
}
impl FixedBaselineSession {
    pub fn examples_only() -> R<Self> {
        let mut canonical = Canonical::default();
        let fixed = manifest_one(&mut canonical, FIXED_BASELINE, &FIXED_TARGET, 338)?;
        Ok(Self {
            canonical,
            fixed,
            rule_sources: Vec::new(),
        })
    }
    pub fn expanded_replay() -> R<Self> {
        let mut base = Self::examples_only()?;
        let extra = manifest_one(&mut base.canonical, REPLAY_CORE, &REPLAY_CORE_TARGET, 520)?;
        for (id, decl) in extra {
            if let Some(prior) = base.fixed.get(&id) {
                // Exact whole declaration block collision resolution across
                // independently stock-authenticated baseline artifacts.
                if *prior != decl {
                    return Err("conflicting fixed baseline declaration".into());
                }
            } else {
                base.fixed.insert(id, decl);
            }
        }
        Ok(base)
    }
    /// Expanded stock baseline with only the 44 explicit stock-rfl generic rules.
    /// Their full closures are checked for exact equality with the prior fixed
    /// manifests. Rule authority remains distinct from ordinary stock matches.
    pub fn expanded_replay_with_rules() -> R<Self> {
        let mut base = Self::expanded_replay()?;
        for (bytes, namespace, roots, count) in [
            (
                STOCK_RULE_EXPORT,
                "StockRules",
                STOCK_RULES.as_slice(),
                84usize,
            ),
            (
                PEANIS_RULE_EXPORT,
                "CheckerRules",
                CHECKER_RULES.as_slice(),
                363usize,
            ),
        ] {
            let target = [namespace, roots[0]];
            let extra = manifest_one(&mut base.canonical, bytes, &target, count)?;
            for (id, decl) in extra {
                if let Some(prior) = base.fixed.get(&id) {
                    if *prior != decl {
                        return Err("conflicting fixed rule dependency".into());
                    }
                } else {
                    base.fixed.insert(id, decl);
                }
            }
            let target = target
                .iter()
                .map(|n| NamePart::Str((*n).into()))
                .collect::<Vec<_>>();
            let bound = restricted::read_bound(bytes, bytes, &target)?;
            base.rule_sources
                .push(rule_source(bound, namespace, roots)?);
        }
        Ok(base)
    }
    pub fn rule_sources(&self) -> &[RuleSource] {
        &self.rule_sources
    }
    pub fn declaration_count(&self) -> usize {
        self.fixed.len()
    }
    /// M22 research: authorize ONLY the immutable proposition and fixed
    /// target name. Candidate bytes are untrusted arbitrary canonical NDJSON;
    /// all baseline declarations are exact matched, and the one new theorem
    /// must still be checked by the actual restricted worker.
    pub fn partition_direct_target_only(&self,candidate:&[u8])->R<BaselinePartition>{
        let proof_name=[NamePart::Str("AuthorizedPAFresh".into()),NamePart::Str("exact_statement".into())];
        let target=[NamePart::Str("PAFresh".into()),NamePart::Str("directProofFresh".into())];
        let auth=restricted::read_bound(DIRECT_TARGET_AUTH,DIRECT_TARGET_AUTH,&proof_name)?;
        let authority_audit=audit_order(&auth)?;
        let mut canonical=self.canonical.clone();
        let authority_ty={
            let mut local=Local::new(&mut canonical,&auth.export.store);
            let mut matched=HashSet::new();
            let mut proposition=None;
            for (a,d) in authority_audit.iter().zip(auth.export.decls.iter()){
                let exact=exact_block(&mut local,d)?;
                for &n in &a.names{
                    let cn=local.n(n)?;
                    if let Some(fixed)=self.fixed.get(&cn){
                        if *fixed!=exact{return Err("authority differs from exact stock baseline".into())}
                        matched.insert(n);
                    }
                }
                if let ExportDecl::Constant(ConstantInfo::Defn(v))=d {
                    if same_simple_name(&auth.export.store,v.cval.name,&["AuthorizedPAFresh","statement"]){
                        if proposition.is_some()||!v.cval.level_params.is_empty()||
                            v.safety!=DefinitionSafety::Safe||
                            auth.export.store.expr_view(v.cval.ty)!=ExprView::Sort(LevelId::ZERO){
                            return Err("invalid fixed proposition authority".into())
                        }
                        proposition=Some(v.value);
                    }
                }
            }
            let prop=proposition.ok_or("fixed proposition authority absent")?;
            // Every constant named by the fixed proposition itself has an
            // exact M11 stock declaration. No authority-local definition can
            // sneak into candidate target under a name only.
            let mut todo=vec![prop];let mut seen=HashSet::new();
            while let Some(e)=todo.pop(){
                if !seen.insert(e){continue}
                let view=auth.export.store.expr_view(e);
                match view {
                    ExprView::Const(n,_) | ExprView::Proj(n,_,_) if !matched.contains(&n)=>
                        return Err("fixed target references nonstock authority".into()),
                    _=>(),
                }
                todo.extend(view.subterms().into_iter().flatten());
            }
            local.e(prop)?
        };
        // Structural decode, canonical reencode and graph validation only.
        // candidate==candidate is NOT authentication; proposition authority
        // comes exclusively from independently stock-compiled DIRECT_TARGET_AUTH.
        let bound=restricted::read_bound(candidate,candidate,&target)?;
        let candidate_ty={
            let mut local=Local::new(&mut canonical,&bound.export.store);
            let mut found=None;
            for d in &bound.export.decls{
                if let ExportDecl::Constant(ConstantInfo::Thm(v))=d {
                    if v.cval.name==bound.target{
                        if found.is_some()||!v.cval.level_params.is_empty()||
                            v.all.as_slice()!=[bound.target]{
                            return Err("invalid target declaration shape".into())
                        }
                        found=Some(local.e(v.cval.ty)?);
                    }
                }
            }
            found.ok_or("candidate theorem absent")?
        };
        if candidate_ty!=authority_ty{return Err("candidate proposition differs from fixed authorized target".into())}
        partition_bound(canonical,&self.fixed,bound)
    }

    /// Candidate descriptors never mutate the immutable fixed baseline.
    /// Each candidate gets a private exact clone of the base descriptor arena.
    pub fn partition(
        &self,
        candidate: &[u8],
        expected: &[u8],
        target: &[NamePart],
    ) -> R<BaselinePartition> {
        partition_using(
            self.canonical.clone(),
            &self.fixed,
            candidate,
            expected,
            target,
        )
    }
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
    FixedBaselineSession::examples_only()?.partition(candidate, expected, target)
}

/// Expanded immutable common proof-kernel/ReplayBlock baseline. Does not
/// include any candidate-specific Replay namespace declaration.
pub fn partition_fixed_replay_core(
    candidate: &[u8],
    expected: &[u8],
    target: &[NamePart],
) -> R<BaselinePartition> {
    FixedBaselineSession::expanded_replay()?.partition(candidate, expected, target)
}

fn same_simple_name(t:&Frozen,mut n:NameId,parts:&[&str])->bool{
    for p in parts.iter().rev(){
        match t.name_view(n){
            NameView::Str(parent,s) if t.str(s)==*p=>n=parent,
            _=>return false,
        }
    }
    n==NameId::ANONYMOUS
}
fn partition_using(
    canonical: Canonical,
    fixed: &FixedManifest,
    candidate: &[u8],
    expected: &[u8],
    target: &[NamePart],
) -> R<BaselinePartition> {
    let bound = restricted::read_bound(candidate, expected, target)?;
    partition_bound(canonical,fixed,bound)
}
fn partition_bound(mut canonical:Canonical,fixed:&FixedManifest,bound:BoundExport)->R<BaselinePartition>{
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

const STOCK_RULE_EXPORT: &[u8] = include_bytes!("baseline_rules_stock.ndjson");
const PEANIS_RULE_EXPORT: &[u8] = include_bytes!("baseline_rules_peanis.ndjson");
const STOCK_RULES: [&str; 20] = [
    "boolFalse",
    "boolTrue",
    "decideFalse",
    "decideTrue",
    "natZero",
    "natSucc",
    "decideIsTrue",
    "decideIsFalse",
    "boolAndFalse",
    "boolAndTrue",
    "boolOrFalse",
    "boolOrTrue",
    "decideTrueEqTrue",
    "decideFalseEqTrue",
    "decideTrueEqFalse",
    "decideFalseEqFalse",
    "ofNatNat",
    "hAddNat",
    "natAddZero",
    "natAddSucc",
];
const CHECKER_RULES: [&str; 24] = [
    "scopedBot",
    "scopedEq",
    "scopedMem",
    "scopedImp",
    "scopedAllN",
    "scopedAllS",
    "termVar",
    "termZero",
    "termSucc",
    "termAdd",
    "termMul",
    "firstImp",
    "firstAllN",
    "firstAllS",
    "firstMem",
    "firstEq",
    "firstBot",
    "permitsPA",
    "passedMk",
    "restMk",
    "ctxMk",
    "certMk",
    "takeZero",
    "takeIntro",
];

/// One exact reflexive rule in a separately immutable, independently stock
/// compiled fixed export. These fields are not writable by the caller.
pub struct AuthorizedRule {
    name: NameId,
    ty: ExprId,
    proof: ExprId,
    lhs: ExprId,
    rhs: ExprId,
}
impl AuthorizedRule {
    pub fn name(&self) -> NameId {
        self.name
    }
    pub fn ty(&self) -> ExprId {
        self.ty
    }
    pub fn proof(&self) -> ExprId {
        self.proof
    }
    pub fn lhs(&self) -> ExprId {
        self.lhs
    }
    pub fn rhs(&self) -> ExprId {
        self.rhs
    }
}
pub struct RuleSource {
    bound: BoundExport,
    rules: Vec<AuthorizedRule>,
}
impl RuleSource {
    pub fn export(&self) -> &Export {
        &self.bound.export
    }
    pub fn rules(&self) -> &[AuthorizedRule] {
        &self.rules
    }
}
fn exact_name(t: &Frozen, mut n: NameId, parts: &[&str]) -> bool {
    for s in parts.iter().rev() {
        match t.name_view(n) {
            NameView::Str(p, v) if t.str(v) == *s => n = p,
            _ => return false,
        }
    }
    matches!(t.name_view(n), NameView::Anonymous)
}
fn find_decl(e: &Export, parts: &[&str]) -> R<ConstantInfo> {
    let mut found = None;
    for d in &e.decls {
        for c in d.constants() {
            if exact_name(&e.store, c.name(), parts) {
                if found.is_some() {
                    return Err("duplicate authorized rule name".into());
                }
                found = Some(c);
            }
        }
    }
    found.ok_or_else(|| "missing authorized rule name".into())
}
fn const_spine(t: &Frozen, mut e: ExprId) -> R<(NameId, LevelsId, Vec<ExprId>)> {
    let mut args = Vec::new();
    while let ExprView::App(f, a) = t.expr_view(e) {
        args.push(a);
        e = f
    }
    args.reverse();
    match t.expr_view(e) {
        ExprView::Const(n, ls) => Ok((n, ls, args)),
        _ => Err("authorized rule lacks exact constant head".into()),
    }
}
fn verify_rfl_alias(e: &Export) -> R<()> {
    let t = &e.store;
    let ConstantInfo::Defn(r) = find_decl(e, &["rfl"])? else {
        return Err("rfl must be a definition".into());
    };
    if r.safety != DefinitionSafety::Safe || r.cval.level_params.len() != 1 {
        return Err("unexpected rfl metadata".into());
    }
    let ExprView::Pi(_, a, p, BinderInfo::Implicit) = t.expr_view(r.cval.ty) else {
        return Err("unexpected rfl type".into());
    };
    let ExprView::Pi(_, b, body, BinderInfo::Implicit) = t.expr_view(p) else {
        return Err("unexpected rfl type".into());
    };
    let ExprView::Lam(_, va, v, BinderInfo::Implicit) = t.expr_view(r.value) else {
        return Err("unexpected rfl value".into());
    };
    let ExprView::Lam(_, vb, vbody, BinderInfo::Implicit) = t.expr_view(v) else {
        return Err("unexpected rfl value".into());
    };
    let ExprView::Sort(l) = t.expr_view(a) else {
        return Err("unexpected rfl type universe".into());
    };
    if t.level_view(l) != LevelView::Param(r.cval.level_params[0])
        || a != va
        || b != vb
        || !matches!(t.expr_view(b), ExprView::BVar(0))
    {
        return Err("unexpected rfl typed binders".into());
    }
    let (h, ls, args) = const_spine(t, body)?;
    let (vhead, vls, vs) = const_spine(t, vbody)?;
    if !exact_name(t, h, &["Eq"])
        || !exact_name(t, vhead, &["Eq", "refl"])
        || ls != vls
        || t.levels(ls) != [l]
        || args.len() != 3
        || vs.len() != 2
        || args[0] != vs[0]
        || args[1] != vs[1]
        || args[1] != args[2]
        || !matches!(t.expr_view(args[0]), ExprView::BVar(1))
        || !matches!(t.expr_view(args[1]), ExprView::BVar(0))
    {
        return Err("rfl is not the exact reflexivity alias".into());
    }
    Ok(())
}
fn rule_source(bound: BoundExport, namespace: &str, roots: &[&str]) -> R<RuleSource> {
    verify_rfl_alias(&bound.export)?;
    let t = &bound.export.store;
    let mut rules = Vec::new();
    for root in roots {
        let ConstantInfo::Thm(c) = find_decl(&bound.export, &[namespace, root])? else {
            return Err("authorized rule must be theorem".into());
        };
        let (h, ls, args) = const_spine(t, c.cval.ty)?;
        let (v, vl, vs) = const_spine(t, c.value)?;
        if !exact_name(t, h, &["Eq"])
            || !exact_name(t, v, &["rfl"])
            || ls != vl
            || args.len() != 3
            || vs.len() != 2
            || args[0] != vs[0]
            || (vs[1] != args[1] && vs[1] != args[2])
        {
            return Err("authorized rule is not a saved exact reflexive Eq witness".into());
        }
        rules.push(AuthorizedRule {
            name: c.cval.name,
            ty: c.cval.ty,
            proof: c.value,
            lhs: args[1],
            rhs: args[2],
        });
    }
    // Only explicitly listed rules authorize this interface, never arbitrary
    // equality theorems, even if they are present in a fixed closure.
    Ok(RuleSource { bound, rules })
}

#[cfg(test)]
mod expanded_tests {
    use super::*;
    #[test]
    fn fixed_union_and_explicit_rules() {
        let base = FixedBaselineSession::expanded_replay_with_rules().unwrap();
        assert_eq!(base.declaration_count(), 570);
        assert_eq!(
            base.rule_sources()
                .iter()
                .map(|s| s.rules().len())
                .sum::<usize>(),
            44
        );
        let sources = base.rule_sources();
        assert_eq!(sources.len(), 2);
        assert_eq!(sources[0].rules().len(), 20);
        assert_eq!(sources[1].rules().len(), 24);
        // Nonreflexive stock equality theorem is not a reduction rule.
        let target = REPLAY_CORE_TARGET
            .iter()
            .map(|s| NamePart::Str((*s).into()))
            .collect::<Vec<_>>();
        let bound = restricted::read_bound(REPLAY_CORE, REPLAY_CORE, &target).unwrap();
        assert!(rule_source(bound, "Peanis", &["nonexistent"]).is_err());
        let bound = restricted::read_bound(REPLAY_CORE, REPLAY_CORE, &target).unwrap();
        assert!(rule_source(bound, "Peanis", &["consistent"]).is_err());
        let target = [
            NamePart::Str("Examples".into()),
            NamePart::Str("zero_add".into()),
        ];
        // Rejected candidate cannot alter the immutable fixed authority.
        let mut bad = FIXED_BASELINE.to_vec();
        bad[0] ^= 1;
        assert!(base.partition(&bad, FIXED_BASELINE, &target).is_err());
        let p = base
            .partition(FIXED_BASELINE, FIXED_BASELINE, &target)
            .unwrap();
        assert_eq!(
            p.blocks()
                .iter()
                .filter(|b| b.class() == BlockClass::NewConstant)
                .count(),
            1
        );
        assert_eq!(base.declaration_count(), 570);
    }
}

#[path = "data_binding.rs"]
pub mod data_binding;
