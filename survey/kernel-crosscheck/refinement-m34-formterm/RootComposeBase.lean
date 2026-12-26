import ActualTerm
import ActualForm
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def N : RExpr := NatIotaAuthority.nty
def T : RExpr := .const `Peanis.Term []
def F : RExpr := .const `Peanis.Form []
def ap := SleanIota.apps
def arrow (A B:RExpr) := RExpr.pi A B
def fn (args:List RExpr) (r:RExpr) : RExpr := args.foldr arrow r
abbrev Eq (g:List RExpr) (a b:RExpr) := EqR FormTermAuthority.C FormTermAuthority.rules 0 g a b N

/-- Extract a typed *specific* terminal witness only from actual scoped
source readback, exact event index, actual terminal raw ID and exact
expected independent semantic context/expressions. -/
def bound (o:NativeNatIota.Obs) (events:List NativeNatIota.Event) (j v:Nat)
    (g:List RExpr) (l r:RExpr) : Option (PLift (Eq g l r)) := do
  let e ← events[j]?
  let q ← NativeFormTerm.post o e N v 12
  if h:q.g=g ∧ q.input=l ∧ q.result=r then
    return ⟨by have hp:=q.proof; rw [h.1,h.2.1,h.2.2] at hp; exact hp⟩
  else none

def fromTerm (j v:Nat) (g:List RExpr) (l r:RExpr) :
    Option (PLift (Eq g l r)) := do bound (←ActualTerm.actualObs) ActualTerm.events j v g l r
def fromForm (j v:Nat) (g:List RExpr) (l r:RExpr) :
    Option (PLift (Eq g l r)) := do bound (←ActualForm.actualObs) ActualForm.events j v g l r

theorem extract {P:Prop} (o:Option (PLift P)) (h:o.isSome=true) : P := by
  obtain ⟨w,_⟩:=Option.isSome_iff_exists.mp h
  exact w.down

end RootCompose
