import Mathlib.Data.List.Permutation
namespace Peanlib.ListPermRecClean
@[elab_as_elim]
def recCF {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) : ∀ l₁ l₂,C l₁ l₂
  | [],is => H0 is
  | t::ts,is => H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is [])
  termination_by ts is => (ts.length+is.length,ts.length)
  decreasing_by
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (ts.length+(is.length+1),ts.length) ((ts.length+1)+is.length,ts.length+1)
    rw [Nat.succ_add]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (is.length+0,is.length) ((ts.length+1)+is.length,ts.length+1)
    apply Prod.Lex.left
    exact Eq.mp (congrArg (fun z=>z<(ts.length+1)+is.length) (Nat.zero_add is.length)) (Nat.add_lt_add_right (Nat.succ_pos ts.length) is.length)
theorem recNil {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (l:List α) : recCF H0 H1 [] l=H0 l := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
theorem recCons {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (t:α) (ts is:List α) :
    recCF H0 H1 (t::ts) is=H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is []) := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
def permAuxCF {α:Type u} (ts is:List α) : List (List α) :=
  recCF (fun _ => []) (fun t ts is ih1 ih2=>(is::ih2).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) ih1) ts is
def permCF {α:Type u} (l:List α) : List (List α) := l::permAuxCF l []
theorem auxNil {α:Type u} (l:List α) : permAuxCF [] l=[] := by
  delta permAuxCF
  exact recNil _ _ _
theorem auxCons {α:Type u} (t:α) (ts is:List α) :
    permAuxCF (t::ts) is=(permCF is).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) (permAuxCF ts (t::is)) := by
  delta permCF
  delta permAuxCF
  exact recCons _ _ _ _ _
end Peanlib.ListPermRecClean
#print axioms Peanlib.ListPermRecClean.recCF
#print axioms Peanlib.ListPermRecClean.permAuxCF
#print axioms Peanlib.ListPermRecClean.permCF
#print axioms Peanlib.ListPermRecClean.auxNil
#print axioms Peanlib.ListPermRecClean.auxCons

#print axioms Peanlib.ListPermRecClean.recNil
#print axioms Peanlib.ListPermRecClean.recCons


open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `List.permutationsAux levels) (mkConst `Peanlib.ListPermRecClean.permAuxCF levels) | throwError "kernel rejected native permutationsAux identity"
  let .ok true := Kernel.isDefEq env {} (mkConst `List.permutations levels) (mkConst `Peanlib.ListPermRecClean.permCF levels) | throwError "kernel rejected native permutations identity"
  IO.println "kernel native permutations definitional identity"
