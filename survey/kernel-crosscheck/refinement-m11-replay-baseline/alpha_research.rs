//! Research-only exact paired alpha canonicalization, no kernel acceptance.
#![forbid(unsafe_code)]
use super::{
    restricted::{NamePart, read_bound},
    write::{self, Num},
};
use slean_term::{
    decl::{ExportDecl, Parts},
    *,
};
use std::{collections::HashMap, hash::Hash, sync::Arc};

type R<T> = Result<T, String>;
type I = u64;
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum N {
    Anon,
    Str(I, String),
    Num(I, String),
}
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum L {
    Zero,
    Succ(I),
    Max(I, I),
    IMax(I, I),
    Param(I),
}
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum E {
    BVar(u32),
    Sort(I),
    Const(I, Vec<I>),
    App(I, I),
    Lam(I, I, BinderInfo),
    Pi(I, I, BinderInfo),
    Let(I, I, I, bool),
    Proj(I, u32, I),
    Nat(String),
    MDataEmpty(I),
}
#[derive(Default, Clone)]
struct Canonical {
    ns: HashMap<N, I>,
    ls: HashMap<L, I>,
    es: HashMap<E, I>,
}
fn intern<K: Eq + Hash>(m: &mut HashMap<K, I>, key: K) -> R<I> {
    let n = I::try_from(m.len()).map_err(|_| "canonical index overflow")?;
    // Exact descriptor identity: even a hash collision is resolved by Eq.
    Ok(*m.entry(key).or_insert(n))
}
struct Local<'a> {
    c: &'a mut Canonical,
    t: &'a Frozen,
    ns: HashMap<NameId, I>,
    ls: HashMap<LevelId, I>,
    es: HashMap<ExprId, I>,
}
impl<'a> Local<'a> {
    fn new(c: &'a mut Canonical, t: &'a Frozen) -> Self {
        Self {
            c,
            t,
            ns: HashMap::new(),
            ls: HashMap::new(),
            es: HashMap::new(),
        }
    }
    fn n(&mut self, n: NameId) -> R<I> {
        let mut walk = vec![(n, false)];
        while let Some((i, done)) = walk.pop() {
            if self.ns.contains_key(&i) {
                continue;
            }
            let v = self.t.name_view(i);
            if !done {
                walk.push((i, true));
                match v {
                    NameView::Str(p, _) | NameView::Num(p, _) => walk.push((p, false)),
                    NameView::Anonymous => {}
                }
                continue;
            }
            let k = match v {
                NameView::Anonymous => N::Anon,
                NameView::Str(p, s) => N::Str(self.ns[&p], self.t.str(s).to_string()),
                NameView::Num(p, k) => {
                    N::Num(self.ns[&p], self.t.name_number_digits(k).into_owned())
                }
            };
            let x = intern(&mut self.c.ns, k)?;
            self.ns.insert(i, x);
        }
        self.ns
            .get(&n)
            .copied()
            .ok_or_else(|| "missing canonical name".into())
    }
    fn l(&mut self, l: LevelId) -> R<I> {
        let mut walk = vec![(l, false)];
        while let Some((i, done)) = walk.pop() {
            if self.ls.contains_key(&i) {
                continue;
            }
            let v = self.t.level_view(i);
            if !done {
                walk.push((i, true));
                match v {
                    LevelView::Succ(a) => walk.push((a, false)),
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        walk.extend([(b, false), (a, false)])
                    }
                    LevelView::Zero | LevelView::Param(_) => {}
                    _ => return Err("unsupported level in alpha identity".into()),
                }
                continue;
            }
            let k = match v {
                LevelView::Zero => L::Zero,
                LevelView::Succ(a) => L::Succ(self.ls[&a]),
                LevelView::Max(a, b) => L::Max(self.ls[&a], self.ls[&b]),
                LevelView::IMax(a, b) => L::IMax(self.ls[&a], self.ls[&b]),
                LevelView::Param(n) => L::Param(self.n(n)?),
                _ => return Err("unsupported level in alpha identity".into()),
            };
            let x = intern(&mut self.c.ls, k)?;
            self.ls.insert(i, x);
        }
        self.ls
            .get(&l)
            .copied()
            .ok_or_else(|| "missing canonical level".into())
    }
    fn e(&mut self, e: ExprId) -> R<I> {
        if e == ExprId::NONE {
            return Err("absent expression in alpha identity".into());
        }
        let mut walk = vec![(e, false)];
        while let Some((i, done)) = walk.pop() {
            if self.es.contains_key(&i) {
                continue;
            }
            let v = self.t.expr_view(i);
            if !done {
                walk.push((i, true));
                match v {
                    ExprView::App(f, a) => walk.extend([(a, false), (f, false)]),
                    ExprView::Lam(_, a, b, _) | ExprView::Pi(_, a, b, _) => {
                        walk.extend([(b, false), (a, false)])
                    }
                    ExprView::Let(_, a, v, b, _) => {
                        walk.extend([(b, false), (v, false), (a, false)])
                    }
                    ExprView::Proj(_, _, a) | ExprView::MData(_, a) => walk.push((a, false)),
                    ExprView::BVar(_)
                    | ExprView::Sort(_)
                    | ExprView::Const(_, _)
                    | ExprView::Nat(_) => {}
                    _ => return Err("unsupported expression in alpha identity".into()),
                }
                continue;
            }
            let k = match v {
                ExprView::BVar(j) => E::BVar(j),
                ExprView::Sort(l) => E::Sort(self.l(l)?),
                ExprView::Const(n, ls) => {
                    let n = self.n(n)?;
                    let ls = self
                        .t
                        .levels(ls)
                        .to_vec()
                        .into_iter()
                        .map(|l| self.l(l))
                        .collect::<R<Vec<_>>>()?;
                    E::Const(n, ls)
                }
                ExprView::App(f, a) => E::App(self.es[&f], self.es[&a]),
                // ONLY display binder names are discarded. Indices and all other fields survive.
                ExprView::Lam(_, a, b, bi) => E::Lam(self.es[&a], self.es[&b], bi),
                ExprView::Pi(_, a, b, bi) => E::Pi(self.es[&a], self.es[&b], bi),
                ExprView::Let(_, a, v, b, nd) => E::Let(self.es[&a], self.es[&v], self.es[&b], nd),
                ExprView::Proj(n, j, a) => E::Proj(self.n(n)?, j, self.es[&a]),
                ExprView::Nat(NatValue::Small(n)) => E::Nat(n.to_string()),
                ExprView::Nat(NatValue::Big(n)) => E::Nat(self.t.nat(n).to_string()),
                ExprView::MData(m, a) if self.t.mdata(m).0.is_empty() => E::MDataEmpty(self.es[&a]),
                _ => return Err("unsupported expression or nonempty metadata".into()),
            };
            let x = intern(&mut self.c.es, k)?;
            self.es.insert(i, x);
        }
        self.es
            .get(&e)
            .copied()
            .ok_or_else(|| "missing canonical expr".into())
    }
}
impl Parts<NameId, ExprId, u32> for Local<'_> {
    type Name = I;
    type Expr = I;
    type Count = u32;
    type Error = String;
    fn name(&mut self, n: NameId) -> R<I> {
        self.n(n)
    }
    fn expr(&mut self, e: ExprId) -> R<I> {
        self.e(e)
    }
    fn count(&mut self, c: u32, _: &'static str) -> R<u32> {
        Ok(c)
    }
}
#[derive(Clone, Eq, PartialEq)]
struct ExactDecl {
    // Actual full block, including declaration kinds, counts, types, values, rules, flags.
    // Exact shared canonical IDs identify the normalized node descriptors in this session only.
    typed: ExportDecl<I, I, u32>,
    writer_bytes: Vec<u8>,
}
type Manifest = HashMap<I, (String, Arc<ExactDecl>)>;

/// Paired, exact authenticated comparison. This is a diagnostic, not an incremental
/// kernel acceptance mechanism. Caller must independently authenticate each expected export
/// and target as stock checked; we never authenticate a candidate using its own bytes.
pub struct AlphaComparison {
    pub identical: Vec<String>,
    pub changed: Vec<String>,
    pub absent: Vec<String>,
}

fn manifest(
    c: &mut Canonical,
    candidate: &[u8],
    expected: &[u8],
    target: &[NamePart],
) -> R<Manifest> {
    let bound = read_bound(candidate, expected, target)?;
    let mut map = Local::new(c, &bound.export.store);
    let mut out = HashMap::new();
    for d in &bound.export.decls {
        // Map all declaration fields through the same exact shared interner.
        let typed = d.clone().map(&mut map)?;
        let mut writer_bytes = Vec::new();
        write::decl(&mut writer_bytes, &typed, |c| Num::Small(u64::from(*c)));
        let entry = Arc::new(ExactDecl {
            typed,
            writer_bytes,
        });
        for a in d.constants() {
            if a.name() == bound.target {
                continue;
            }
            let k = map.n(a.name())?;
            let title = bound.export.store.name_to_string(a.name());
            if out.insert(k, (title, Arc::clone(&entry))).is_some() {
                return Err("duplicate exact canonical declaration name".into());
            }
        }
    }
    Ok(out)
}
/// Rebuilds from full authenticated baseline bytes, and compares typed data and
/// actual writer prehash bytes (not hashes), in a single shared namespace arena.
/// Results are meaningful only for this pair; IDs/bytes are never persisted as a transferable certificate.
pub fn compare_authenticated(
    base_candidate: &[u8],
    base_expected: &[u8],
    base_target: &[NamePart],
    candidate: &[u8],
    expected: &[u8],
    target: &[NamePart],
) -> R<AlphaComparison> {
    let mut canonical = Canonical::default();
    let base = manifest(&mut canonical, base_candidate, base_expected, base_target)?;
    let cand = manifest(&mut canonical, candidate, expected, target)?;
    let mut out = AlphaComparison {
        identical: vec![],
        changed: vec![],
        absent: vec![],
    };
    for (k, (name, val)) in cand {
        match base.get(&k) {
            Some((_, v)) if *v == val => out.identical.push(name),
            Some(_) => out.changed.push(name),
            None => out.absent.push(name),
        }
    }
    out.identical.sort();
    out.changed.sort();
    out.absent.sort();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn line(out: &mut Vec<u8>, f: impl FnOnce(&mut Vec<u8>)) {
        f(out);
        out.push(b'\n')
    }
    // Protocol fixture; not a stock authentication or a claim it typechecks.
    fn fixture(alpha: bool, bi: BinderInfo, dep: &str) -> Vec<u8> {
        let mut out = vec![];
        line(&mut out, |o| {
            write::meta(o, "4.33.1", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6")
        });
        for (id, s) in [(1, "target"), (2, "shared"), (3, "x"), (4, "y"), (5, dep)] {
            line(&mut out, |o| write::name_str(o, id, 0, s));
        }
        line(&mut out, |o| write::expr_sort(o, 0, 0));
        line(&mut out, |o| write::expr_bvar(o, 1, Num::Small(0)));
        line(&mut out, |o| write::expr_lam(o, 2, 3, 0, 1, bi));
        let next = if alpha {
            line(&mut out, |o| write::expr_lam(o, 3, 4, 0, 1, bi));
            3
        } else {
            2
        };
        let app_id = next + 1;
        line(&mut out, |o| write::expr_app(o, app_id, 2, next));
        line(&mut out, |o| write::expr_const(o, app_id + 1, 5, &[]));
        line(&mut out, |o| {
            write::expr_app(o, app_id + 2, app_id, app_id + 1)
        });
        for n in [1, 2] {
            let d = format!(
                "{{\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":0,\"value\":{}}}}}\n",
                app_id + 2
            );
            out.extend_from_slice(d.as_bytes());
        }
        out
    }
    fn compare(a: &[u8], b: &[u8]) -> AlphaComparison {
        let t = [NamePart::Str("target".into())];
        compare_authenticated(a, a, &t, b, b, &t).unwrap()
    }
    #[test]
    fn sharing_and_names_only() {
        let a = fixture(false, BinderInfo::Default, "dependency");
        let b = fixture(true, BinderInfo::Default, "dependency");
        assert_eq!(compare(&a, &b).identical, vec!["shared"]);
        let c = fixture(true, BinderInfo::Implicit, "dependency");
        assert_eq!(compare(&a, &c).changed, vec!["shared"]);
        let d = fixture(true, BinderInfo::Default, "otherDependency");
        assert_eq!(compare(&a, &d).changed, vec!["shared"]);
        let t = [NamePart::Str("target".into())];
        assert!(compare_authenticated(&a, &a, &t, &b, &a, &t).is_err());
    }
}

#[path = "baseline_research.rs"]
pub mod baseline_research;
