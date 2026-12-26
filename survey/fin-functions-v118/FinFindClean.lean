import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFindClean

theorem nonemptyPos {n : Nat} {p : Fin n → Prop} (h : ∃ k, p k) : 0<n := by
  obtain ⟨i,_⟩ := h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

def findX {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) :
    {i : Fin n // p i ∧ ∀ j : Fin n, j<i → ¬p j} :=
  go n (fun j hm => False.elim (Nat.not_lt_zero _ (Eq.mp (congrArg (fun k : Nat => j<k) (Nat.sub_self n)) hm)))
where
  go (m : Nat) (hj : ∀ j (hm : j<n-m), ¬p ⟨j,Nat.lt_of_lt_of_le hm (Nat.sub_le n m)⟩) :
      {i : Fin n // p i ∧ ∀ j : Fin n, j<i → ¬p j} :=
    match m with
    | m+1 =>
      if hnm : p ⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩
      then ⟨⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩,⟨hnm,fun j hjlt => hj j.val hjlt⟩⟩
      else go m (fun j hm hjp => by
        have e : n-(m+1)=(n-m)-1 := Nat.sub_succ n m
        cases hdiff : n-m with
        | zero => exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun z : Nat => j<z) hdiff) hm)
        | succ t =>
          have hk : n-(m+1)=t := e.trans (congrArg (fun z : Nat => z-1) hdiff)
          have hjle : j≤t := Nat.le_of_lt_succ (Eq.mp (congrArg (fun z : Nat => j<z) hdiff) hm)
          by_cases hJ : j=t
          · apply hnm
            have he : j=n-(m+1) := hJ.trans hk.symm
            exact Eq.mp (congrArg p (Fin.ext he)) hjp
          · have hjlt : j<n-(m+1) := Eq.mpr (congrArg (fun z : Nat => j<z) hk) (Nat.lt_of_le_of_ne hjle hJ)
            exact hj j hjlt hjp)
    | 0 => False.elim (h.elim (fun i hi => hj i.val i.isLt hi))

def find {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) : Fin n := (findX p h).1

theorem findSpec {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) : p (find p h) := (findX p h).2.1

theorem findMin {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) :
    ∀ j : Fin n, j<find p h → ¬p j := (findX p h).2.2

end Peanlib.FinFindClean
#print axioms Peanlib.FinFindClean.findX
#print axioms Peanlib.FinFindClean.find
#print axioms Peanlib.FinFindClean.findSpec
#print axioms Peanlib.FinFindClean.findMin
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.find) (mkConst `Peanlib.FinFindClean.find) | throwError "kernel rejected Fin.find implementation"
  IO.println "kernel Fin.find definitional identity"
