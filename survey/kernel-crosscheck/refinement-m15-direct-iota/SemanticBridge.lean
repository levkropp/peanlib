import Iota
import IotaSource
namespace SleanIota
open Lean4Lean RestrictedDependent CompactDependent TypedConversion TypedIota

/-- Preserve the actual source mk_apps result: an application spine, not a
pre-beta-normalized term. The source's whnf loop subsequently contracts
lambda heads; here typed equality connects the exact raw source readback. -/
def apps : RExpr → List RExpr → RExpr
  | f,[] => f
  | f,a::as => apps (.app f a) as

structure RulePi (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) where
  domain : RExpr
  body : RExpr
  proof : EqR C rs u g q.lhs q.rhs (.pi domain body)

def forceRulePi (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) : Option (RulePi C rs u g q) :=
  match ht : q.type with
  | .pi A B => some ⟨A,B,ht ▸ q.proof⟩
  | t => do
    let .sort l ← inferR C.sig u g t | none
    let p ← typeToPi C u g l 1024 t
    some ⟨p.domain,p.body,.defeqDF (p.eq.mono (includeRules C rs)) (ht ▸ q.proof)⟩

structure RawApps (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (lhs rhs : RExpr) (args : List RExpr) where
  type : RExpr
  proof : EqR C rs u g (apps lhs args) (apps rhs args) type

/-- Proof-carrying dependent application of exactly the source-assembled
arguments, including any surplus applications after the major. -/
def rawApps (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr) :
    (q : AppliedRule C rs u g) → (args : List RExpr) →
    Option (RawApps C rs u g q.lhs q.rhs args)
  | q,[] => some ⟨q.type,q.proof⟩
  | q,a::as => do
    let pi ← forceRulePi C rs u g q
    let pa ← checkedC C u g a pi.domain
    have hp : EqR C rs u g (.app q.lhs a) (.app q.rhs a) (inst a pi.body 0) := by
      simp only [EqR,erase,erase_inst]
      exact .appDF pi.proof (pa.down.mono (includeRules C rs))
    let q' : AppliedRule C rs u g := ⟨.app q.lhs a,.app q.rhs a,inst a pi.body 0,hp⟩
    let out ← rawApps C rs u g q' as
    return ⟨out.type,out.proof⟩

/-- Proof-producing bounded equality search to an exact candidate. A failed
normalization never grants conversion; every step carries a typed proof.
The initial reflexivity witness is derived from the authenticated rule
equality, so no redundant whole-tree inference is necessary at the leaf. -/
def seek (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (target t : RExpr) :
    Nat → (e : RExpr) → EqR C rs u g e e t → Option (PLift (EqR C rs u g e target t))
  | 0,e,p => if h : compact e = compact target then
      some ⟨by
        have eh := congrArg erase h
        rw [compact_erase,compact_erase] at eh
        simp only [EqR] at p ⊢
        rw [← eh]
        exact p⟩ else none
  | fuel+1,e,p =>
    if h : compact e = compact target then
      some ⟨by
        have eh := congrArg erase h
        rw [compact_erase,compact_erase] at eh
        simp only [EqR] at p ⊢
        rw [← eh]
        exact p⟩
    else do
      let step ← reduceOne C rs u g 1024 e t
      let q ← seek C rs u g target t fuel step.next (.trans (.symm step.proof) step.proof)
      some ⟨.trans step.proof q.down⟩

/-- Complete typed equality witness for an ordinary source iota reduction,
conditional on the authenticated exact rule equation and source-readback
arguments/result. The source's raw RHS spine must match exactly; only the
LHS lambda wrapper is definitionally brought to the actual candidate. -/
def actualIota (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (r : TypedIota.Rule) (hr : r ∈ rs) (ls : List VLevel) (args : List RExpr)
    (candidate sourceResult t : RExpr) : Option (PLift (EqR C rs u g candidate sourceResult t)) := do
  let q ← instantiateRule C rs u g r hr ls
  let p ← rawApps C rs u g q args
  if hx : apps q.rhs args = sourceResult then
    let adjusted ← adjustType C rs u g (apps q.lhs args) (apps q.rhs args) p.type t p.proof
    -- adjustType may only change the type: preserve exact RHS by construction.
    if ha : adjusted.next = sourceResult then
      have hright : EqR C rs u g (apps q.lhs args) sourceResult t := ha ▸ adjusted.proof
      let hleft ← seek C rs u g candidate t 1024 (apps q.lhs args) (.trans hright (.symm hright))
      some ⟨.trans (.symm hleft.down) hright⟩
    else none
  else none

#print axioms forceRulePi
#print axioms rawApps
#print axioms seek
#print axioms actualIota
end SleanIota