import Lean4Lean.Theory.VExpr
namespace RestrictedDependent
open Lean4Lean
-- Abstract actual nonframe fast run. Slots include used prefix only;
-- unused fixed-array cells omitted. Collapse/frame branch deliberately not modeled.
structure Run where
  head : VExpr
  slots : List VExpr
  depth : Nat
def runRead (r : Run) (i : Nat) : Option VExpr :=
  if i < r.depth then
    if i = 0 then some r.head else r.slots[i-1]?
  else none
def pushRun (r : Run) (x : VExpr) : Run :=
  ⟨x,r.head :: r.slots,r.depth+1⟩
def rawPushSlots (head : VExpr) (slots : List VExpr) := head :: slots.take 4
def repRun (r : Run) : List VExpr := r.head :: r.slots
def validRun (r : Run) : Prop := r.depth = r.slots.length + 1
-- Actual Pi closure inst_miss: push x then eval original body, under the
-- evaluator representation hypothesis; abstract environment = simultaneous substitution.
def closureInst (sigma : VExpr.Subst) (body x : VExpr) : VExpr :=
  body.subst (sigma.cons x)
end RestrictedDependent
