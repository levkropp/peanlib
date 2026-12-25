#![forbid(unsafe_code)]
//! Isolated restricted normal checker, independent of the NBE checker.
//! Source-linked executable research mode. Not a production replacement.
use slean_olean::ndjson;
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, Frozen, LevelId, LevelsId, NameId, Terms};
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Sort(u32),
    FVar(u32),
    True,
    Pi(Box<Term>, Box<Term>),
    Lam(u32, Box<Term>, Box<Term>),
    App(Box<Term>, Box<Term>),
}
fn mentions(x: u32, t: &Term) -> bool {
    match t {
        Term::Sort(_) | Term::True => false,
        Term::FVar(y) => x == *y,
        Term::Pi(a,b) | Term::App(a,b) => mentions(x,a) || mentions(x,b),
        Term::Lam(y,a,b) => mentions(x,a) || (x != *y && mentions(x,b)),
    }
}

struct Decoder<'a> {
    store: &'a Frozen,
    allocated: HashSet<ExprId>,
    true_name: NameId,
}
impl Decoder<'_> {
    // Every actual row read is preceded by allocated-membership check.
    // The pending tree has a bounded depth, so malformed cycles fail closed.
    fn decode(&self, e: ExprId, depth: u32, fuel: u32, budget: &mut u32) -> Option<Term> {
        if fuel == 0 || *budget == 0 || !self.allocated.contains(&e) {
            return None;
        }
        *budget -= 1;
        match self.store.expr_view(e) {
            ExprView::Sort(l) if l == LevelId::ZERO => Some(Term::Sort(0)),
            ExprView::Const(c, ls) if c == self.true_name && ls == LevelsId::EMPTY => Some(Term::True),
            ExprView::BVar(i) => Some(Term::FVar(depth.checked_sub(1)?.checked_sub(i)?)),
            ExprView::Pi(_, a, b, _) => {
                let a = self.decode(a, depth, fuel - 1, budget)?;
                let b = self.decode(b, depth.checked_add(1)?, fuel - 1, budget)?;
                if mentions(depth, &b) { return None; }
                Some(Term::Pi(Box::new(a), Box::new(b)))
            }
            ExprView::Lam(_, a, b, _) => {
                let a = self.decode(a, depth, fuel - 1, budget)?;
                let b = self.decode(b, depth.checked_add(1)?, fuel - 1, budget)?;
                Some(Term::Lam(depth, Box::new(a), Box::new(b)))
            }
            ExprView::App(f, a) => {
                let f = self.decode(f, depth, fuel - 1, budget)?;
                let a = self.decode(a, depth, fuel - 1, budget)?;
                Some(Term::App(Box::new(f), Box::new(a)))
            }
            _ => None,
        }
    }
}

fn lookup(x: u32, ctx: &[(u32,Term)]) -> Option<Term> {
    ctx.iter().find(|(y,_)| *y == x).map(|(_,t)| t.clone())
}
fn infer(ctx: &[(u32,Term)], t: &Term) -> Option<Term> {
    match t {
        Term::Sort(u) => Some(Term::Sort(u.checked_add(1)?)),
        Term::FVar(x) => lookup(*x,ctx),
        Term::True => Some(Term::Sort(0)),
        Term::Pi(a,b) => {
            let Term::Sort(u) = infer(ctx,a)? else { return None; };
            let Term::Sort(v) = infer(ctx,b)? else { return None; };
            Some(Term::Sort(if v == 0 { 0 } else { u.max(v) }))
        }
        Term::Lam(x,a,body) => {
            if lookup(*x,ctx).is_some() { return None; }
            let Term::Sort(_) = infer(ctx,a)? else { return None; };
            let mut new = Vec::with_capacity(ctx.len()+1);
            new.push((*x,(**a).clone()));
            new.extend_from_slice(ctx);
            let b = infer(&new,body)?;
            if mentions(*x,&b) { return None; }
            Some(Term::Pi(a.clone(),Box::new(b)))
        }
        Term::App(f,a) => {
            let Term::Pi(d,b) = infer(ctx,f)? else { return None; };
            let at = infer(ctx,a)?;
            if at == *d { Some(*b) } else { None }
        }
    }
}
fn theorem_gate(expected: &Term, value: &Term) -> bool {
    infer(&[],expected) == Some(Term::Sort(0)) && infer(&[],value) == Some(expected.clone())
}

/// Exact authenticated bytes plus a fixed admitted proposition signature.
pub fn check_bound_normal(candidate: &[u8], expected: &[u8], target: &str) -> Result<(), String> {
    if candidate != expected { return Err("bytes not authenticated".into()); }
    let export = ndjson::read_bytes(candidate,1).map_err(|e| e.to_string())?;
    // No extra declarations or external loaders: fixed signature True : Prop,
    // one target theorem. Ctors/recursors must remain inaccessible to term decoder.
    let [ExportDecl::Inductive {types,ctors,recs}, ExportDecl::Constant(ConstantInfo::Thm(t))] =
        export.decls.as_slice() else { return Err("outside fixed restricted environment".into()); };
    let [p] = types.as_slice() else { return Err("outside fixed restricted environment".into()); };
    if export.store.name_to_string(p.cval.name) != "True" || p.is_unsafe ||
        !p.cval.level_params.is_empty() || p.num_params != 0 || p.num_indices != 0 ||
        p.ctors.len() != 1 || ctors.len() != 1 || recs.len() != 1 ||
        t.cval.name == p.cval.name || export.store.name_to_string(t.cval.name) != target ||
        !t.cval.level_params.is_empty() || t.all.as_slice() != [t.cval.name] {
        return Err("outside fixed restricted signature/target".into());
    }
    let mut allocated = HashSet::new();
    export.store.for_each_expr(|id,_| { allocated.insert(id); });
    let decoder = Decoder {store:&export.store, allocated, true_name:p.cval.name};
    let mut budget = 100_000;
    if decoder.decode(p.cval.ty,0,128,&mut budget) != Some(Term::Sort(0)) {
        return Err("baseline does not have type Prop".into());
    }
    let ty = decoder.decode(t.cval.ty,0,128,&mut budget).ok_or("type outside restricted syntax")?;
    let val = decoder.decode(t.value,0,128,&mut budget).ok_or("proof outside restricted syntax")?;
    if !theorem_gate(&ty,&val) { return Err("restricted typing rejected".into()); }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const SAMPLE: &[u8] = include_bytes!("m6_sample.ndjson");
    const WRONG: &[u8] = include_bytes!("m6_wrong.ndjson");
    #[test]
    fn real_restricted_gate_accepts_sample_and_refuses_mismatch() {
        assert_eq!(check_bound_normal(SAMPLE,SAMPLE,"m5sample"), Ok(()));
        assert_eq!(check_bound_normal(SAMPLE,WRONG,"m5sample").unwrap_err(),"bytes not authenticated");
        assert_eq!(check_bound_normal(WRONG,WRONG,"m5sample").unwrap_err(),"restricted typing rejected");
        assert_eq!(check_bound_normal(SAMPLE,SAMPLE,"other").unwrap_err(),"outside fixed restricted signature/target");
    }
}