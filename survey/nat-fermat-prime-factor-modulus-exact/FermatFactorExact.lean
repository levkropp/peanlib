import Replay
import PowerView
import Mathlib.NumberTheory.Fermat
import Lean.Elab.Command
namespace Peanlib.FermatFactorExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PowTotal := ∀ a n:Nat,NEx fun z=>PowPA a n z
abbrev Law := ∀ a n p b x z:Nat,PrimePA p→p≠2→PowPA 2 n b→PowPA a b x→DvdGraphPA p (x+1)→PowPA 2 n.succ z→NEx fun k=>p=k*z+1
abbrev Bundle := NPair PowTotal Law
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FermatFactorExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full Fermat prime modulus PA formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FermatFactorExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem powRealize {a n z:Nat} (h:PowPA a n z) : z=Nat.pow a n := by
  apply Decidable.byContradiction; intro deny
  apply h; intro c cs; apply cs; intro d data; apply data; intro first rest; apply rest; intro next finish
  have row : ∀ i:Nat,i≤n→Cell c d i (Nat.pow a i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih=>intro h; have live:i<n:=h; exact next i _ ((nLtIff _ _).mpr live) (ih (Nat.le_of_lt live))
  exact deny (cellUnique finish (row n (Nat.le_refl _)))
theorem existsFromDvd (p z:Nat) (hp:1≤p) (h:z∣p-1) : ∃ k:Nat,p=k*z+1 := by
  obtain ⟨k,hk⟩:=h
  refine ⟨k,?_⟩
  have E:=Compare.addSub hp
  exact E.symm.trans ((congrArg (Nat.add 1) hk).trans ((Nat.add_comm _ _).trans (congrArg (fun t=>t+1) (Nat.mul_comm _ _))))
theorem modulus : ∀ {a n p:Nat}, factorPrime p→p≠2→p∣(Nat.pow a (Nat.pow 2 n)+1)→∃ k:Nat,p=k*Nat.pow 2 (n+1)+1 := by
  intro a n p hp hp2 h
  let Z:=Nat.pow 2 (n+1)
  have hd : Z∣p-1 := by
    apply (nDvdIff _ _).mp; intro deny
    apply laws; intro total law
    apply total 2 n; intro b pb
    have eb:=powRealize pb; cases eb
    apply total a (Nat.pow 2 n); intro x px
    have ex:=powRealize px; cases ex
    apply total 2 n.succ; intro z pz
    have ez:=powRealize pz; cases ez
    apply law a n p _ _ _ (primePAFromValue p hp) hp2 pb px ((nDvdIff _ _).mpr h) pz
    intro k hk
    have e : 1+Z*k=p := (Nat.add_comm _ _).trans ((congrArg (fun t=>t+1) (Nat.mul_comm _ _)).trans hk.symm)
    exact deny k (Compare.readSub e)
  exact existsFromDvd p Z (Nat.le_of_lt (factorPrimeLower _ hp)) hd
end Peanlib.FermatFactorExact
#print axioms Peanlib.FermatFactorExact.modulus
