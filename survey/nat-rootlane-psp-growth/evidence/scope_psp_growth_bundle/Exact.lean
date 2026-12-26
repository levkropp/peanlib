import Replay
import PowerView
namespace Peanlib.PspGrowthExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def PartA (a p:Nat) := (Nat.pow a p-1)/(a-1)
def PartB (a p:Nat) := (Nat.pow a p+1)/(a+1)
def CleanConstruct (a p:Nat) := PartA a p*PartB a p
theorem aId : ∀ {a b:Nat}, 2≤a→2<b→b<PartA a b := by
  intro a b ha hb
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro law other
  exact deny ((nLtIff _ _).mp (law a (a-1) b (Nat.pow a b) (Nat.pow a b-1) (PartA a b) ((nLeIff _ _).mpr ha) ((nLtIff _ _).mpr hb) ((nsubIff _ _ _).mpr rfl) (powerWitness app a b) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl)))
theorem bId : ∀ {a b:Nat}, 2≤a→2<b→2≤PartB a b := by
  intro a b ha hb
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro law rest; apply rest; intro blaw other
  exact deny ((nLeIff _ _).mp (blaw a b (Nat.pow a b) (PartB a b) ((nLeIff _ _).mpr ha) ((nLtIff _ _).mpr hb) (powerWitness app a b) ((ndivIff _ _ _).mpr rfl)))
theorem growth : ∀ {b:Nat}, 2≤b→∀ {p:Nat}, 2<p→p<CleanConstruct b p := by
  intro b hb p hp
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro alaw rest; apply rest; intro blaw rest; apply rest; intro glaw other
  exact deny ((nLtIff _ _).mp (glaw b (b-1) p (Nat.pow b p) (Nat.pow b p-1) (PartA b p) (PartB b p) ((nLeIff _ _).mpr hb) ((nLtIff _ _).mpr hp) ((nsubIff _ _ _).mpr rfl) (powerWitness app b p) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl)))
theorem abId : ∀ b p:Nat, 2≤b→(∃ h:Nat,p=2*h+1)→CleanConstruct b p=(Nat.pow b (2*p)-1)/(Nat.pow b 2-1) := by
  intro b p hb ho
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro alaw rest; apply rest; intro blaw rest; apply rest; intro glaw rest; apply rest; intro ablaw bpLaw
  exact deny (ablaw b p (b-1) (Nat.pow b p) (Nat.pow b p-1) (PartA b p) (PartB b p) (Nat.pow b (2*p)) (Nat.pow b 2) (Nat.pow b 2-1) (Nat.pow b (2*p)-1) ((Nat.pow b (2*p)-1)/(Nat.pow b 2-1)) ((nLeIff _ _).mpr hb) (fun no=>let ⟨h,e⟩:=ho;no h e) ((nsubIff _ _ _).mpr rfl) (powerWitness app b p) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) (powerWitness app b (2*p)) (powerWitness app b 2) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl))
theorem bpId : ∀ {b p:Nat}, 0<b→1≤p→Nat.pow b (2*p)-1-(Nat.pow b 2-1)=b*(Nat.pow b (p-1)-1)*(Nat.pow b p+b) := by
  intro b p hb hp
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro alaw rest; apply rest; intro blaw rest; apply rest; intro glaw rest; apply rest; intro ablaw bpLaw
  exact deny (bpLaw b p (p-1) (Nat.pow b (p-1)) (Nat.pow b p) (Nat.pow b (2*p)) (Nat.pow b 2) (Nat.pow b (p-1)-1) (Nat.pow b 2-1) (Nat.pow b (2*p)-1) (Nat.pow b (2*p)-1-(Nat.pow b 2-1)) ((nLtIff _ _).mpr hb) ((nLeIff _ _).mpr hp) ((nsubIff _ _ _).mpr rfl) (powerWitness app b (p-1)) (powerWitness app b p) (powerWitness app b (2*p)) (powerWitness app b 2) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl))
end Peanlib.PspGrowthExact
#print axioms Peanlib.PspGrowthExact.aId
#print axioms Peanlib.PspGrowthExact.bId
#print axioms Peanlib.PspGrowthExact.growth
#print axioms Peanlib.PspGrowthExact.abId
#print axioms Peanlib.PspGrowthExact.bpId
