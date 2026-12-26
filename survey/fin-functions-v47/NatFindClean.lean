import Mathlib.Data.Nat.Find
import Lean.Elab.Command
namespace Peanlib.NatFindClean
def lbp (p:Nat→Prop) (m n:Nat) := m=n+1 ∧ ∀ k≤n,¬p k
theorem wfLbp (p:Nat→Prop) (h:∃n,p n) : WellFounded (lbp p) := by
  obtain ⟨n,pn⟩ := h
  have bound : ∀ m k, n≤k+m→Acc (lbp p) k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      exact False.elim (hy n (Eq.mp (congrArg (fun z=>n≤z) (Nat.add_zero k)) hk) pn)
    | succ m ih =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      subst y
      exact ih (k+1) (Eq.mp (congrArg (fun z=>n≤z) ((Nat.add_succ k m).trans (Nat.succ_add k m).symm)) hk)
  exact ⟨fun k=>bound n k (Nat.le_add_left _ _)⟩
noncomputable def findX (p:Nat→Prop) [DecidablePred p] (H:∃n,p n) : {n // p n ∧ ∀ m<n,¬p m} :=
  @WellFounded.fix _ (fun k=>(∀ n<k,¬p n)→{n // p n ∧ ∀m<n,¬p m}) (lbp p) (wfLbp p H)
    (fun m IH al =>
      if pm:p m then ⟨m,pm,al⟩
      else
        have nh : ∀ n≤m,¬p n := fun n hn =>
          if e:n=m then fun hp=>pm (Eq.mp (congrArg p e) hp) else al n (Nat.lt_of_le_of_ne hn e)
        IH _ ⟨rfl,nh⟩ fun n h=>nh n (Nat.le_of_succ_le_succ h))
    0 fun _ h=>False.elim (Nat.not_lt_zero _ h)
noncomputable def find (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) := (findX p h).1
theorem spec (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) : p (find p h) := (findX p h).2.1
theorem min (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) : ∀ m<find p h,¬p m := (findX p h).2.2
end Peanlib.NatFindClean
#print axioms Peanlib.NatFindClean.wfLbp
#print axioms Peanlib.NatFindClean.findX
#print axioms Peanlib.NatFindClean.find
#print axioms Peanlib.NatFindClean.spec
#print axioms Peanlib.NatFindClean.min
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.find) (mkConst `Peanlib.NatFindClean.find) | throwError "kernel rejected Nat.find clone"
  IO.println "kernel Nat.find definitional identity"
