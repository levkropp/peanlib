import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinOptionFind
@[inline] def foldl (n : Nat) (f : α → Fin n → α) (init : α) : α :=
  WellFounded.Nat.fix (fun z : PSigma (fun _ : α => Nat) => match z with | ⟨_,i⟩ => n-i)
    (fun z rec => match z with
      | ⟨x,i⟩ =>
        if h : i<n then rec ⟨f x ⟨i,h⟩,i+1⟩ (by
          change n-(i+1)<n-i
          rw [Nat.sub_succ]
          obtain ⟨k,e⟩ := Nat.le.dest h
          have ep : i+k.succ=n := (Nat.add_succ i k).trans ((Nat.succ_add i k).symm.trans e)
          have he : n-i=k.succ := (congrArg (fun z => z-i) ep.symm).trans (Nat.add_sub_cancel_left i k.succ)
          exact Nat.sub_lt (Eq.mpr (congrArg (fun z => 0<z) he) (Nat.succ_pos k)) (Nat.succ_pos 0)) else x) ⟨init,0⟩
def find {n:Nat} (p:Fin n→Bool) : Option (Fin n) :=
  foldl n (fun r i => r <|> Option.guard p i) none
end Peanlib.FinOptionFind
#print axioms WellFounded.Nat.fix
#print axioms Peanlib.FinOptionFind.foldl
#print axioms Peanlib.FinOptionFind.find
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.find?) (mkConst `Peanlib.FinOptionFind.find) | throwError "kernel rejected Fin.find?"
  IO.println "kernel Fin.find? definitional identity"
