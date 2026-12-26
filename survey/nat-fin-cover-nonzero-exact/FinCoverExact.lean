import GraphHost
import Replay
import Mathlib.Data.Nat.SuccPred
import Lean.Elab.Command
namespace Peanlib.FinCoverExact
open Peanlib.Compare
set_option maxHeartbeats 64000000
abbrev Sub (n m z:Nat) := nPair (nle m n→m+z=n) (nle n m→z=0)
abbrev Gap := ∀ a b:Nat,nle a.succ b→(nle a.succ.succ b→False)→a.succ=b
abbrev NoBetween := ∀ a b c:Nat,a.succ=b→nle a.succ c→(nle c.succ b→False)
abbrev PredNZ := ∀ n j:Nat,(n=0→False)→Sub n 1 j→j.succ=n
abbrev SuccNZ := ∀ n:Nat,n.succ=0→False
abbrev Bundle := nPair Gap (nPair NoBetween (nPair PredNZ SuccNZ))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FinCoverExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "Fin cover PA formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FinCoverExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem gapEq {a b:Nat} (h:a<b) (no:¬a.succ<b) : a.succ=b := by
  apply Decidable.byContradiction; intro deny; apply laws; intro gap _
  exact deny (gap a b ((nltIff _ _).mpr h) (fun e=>no ((nltIff _ _).mp e)))
theorem noBetween {a b c:Nat} (e:a.succ=b) (h:a<c) : ¬c<b := by
  intro h'; apply laws; intro _ rest; apply rest; intro nb _
  exact nb a b c e ((nltIff _ _).mpr h) ((nltIff _ _).mpr h')
theorem predNZ {n:Nat} (h:n≠0) : (n-1).succ=n := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro p _
  exact deny (p n _ h ((nsubIff _ _ _).mpr rfl))
theorem succNZ (n:Nat) : n.succ≠0 := by
  intro h; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ s
  exact s n h
theorem finCover : ∀ {n:Nat} {a b:Fin n}, CovBy a b ↔ CovBy a.val b.val := by
  intro n a b; constructor
  · intro h
    have no : ¬a.val.succ<b.val := by
      intro hmid
      let c:Fin n:=⟨a.val.succ,Nat.lt_trans hmid b.isLt⟩
      exact h.2 (c:=c) (Nat.lt_succ_self _) hmid
    have eq:=gapEq h.1 no
    exact ⟨h.1,fun _ h1 h2=>noBetween eq h1 h2⟩
  · intro h
    have eq:=gapEq h.1 (h.2 (Nat.lt_succ_self _))
    exact ⟨h.1,fun _ h1 h2=>noBetween eq h1 h2⟩
theorem finCoverReverse : ∀ {n:Nat} {a b:Fin n}, CovBy a b → CovBy a.val b.val := by
  intro n a b h; exact finCover.mp h
theorem forallNonzero : ∀ P:Nat→Prop,(∀ i:Nat,i≠0→P i)↔(∀ i:Nat,P (i+1)) := by
  intro P; constructor
  · intro h i; exact h i.succ (succNZ i)
  · intro h i hi
    exact (predNZ hi) ▸ h (i-1)
end Peanlib.FinCoverExact
#print axioms Peanlib.FinCoverExact.finCover
#print axioms Peanlib.FinCoverExact.finCoverReverse
#print axioms Peanlib.FinCoverExact.forallNonzero


