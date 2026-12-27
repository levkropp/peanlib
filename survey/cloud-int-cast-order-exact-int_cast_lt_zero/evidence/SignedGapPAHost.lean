import Replay
import GraphHost
import QuadDifference
import Mathlib.Data.Int.Order.Basic
namespace Peanlib.SignedGapPAHost
open Peanlib.Compare
def reprPair : Int → Nat × Nat
 | .ofNat n => (n,0)
 | .negSucc n => (0,n+1)
theorem reprEq (z:Int) : Peanlib.CheckedQuad.Difference.value (reprPair z).1 (reprPair z).2=z := by
  cases z with
  | ofNat n=>exact Peanlib.CheckedQuad.Difference.pos n
  | negSucc n=>exact Peanlib.CheckedQuad.Difference.neg n
private theorem addLeftCancelCF (a b c:Nat) (h:a+b=a+c) : b=c := by
  induction a with
  | zero=>simpa only [Nat.zero_add] using h
  | succ a ih=>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)
private theorem witnessEq (a b c d n:Nat) (h:(a+n)+d=b+c) :
    Int.add (Peanlib.CheckedQuad.Difference.value a b) (Int.ofNat n)=Peanlib.CheckedQuad.Difference.value c d := by
  change Peanlib.CheckedQuad.Difference.value a b + Int.ofNat n=Peanlib.CheckedQuad.Difference.value c d
  rw [← Peanlib.CheckedQuad.Difference.pos n,← Peanlib.CheckedQuad.Difference.add,Nat.add_zero]
  exact (Peanlib.CheckedQuad.Difference.eq (a+n) b c d).mpr h
theorem gapLE (a b c d:Nat) (h:Peanlib.CheckedQuad.Difference.value a b≤Peanlib.CheckedQuad.Difference.value c d) :
    ∃ n:Nat, Int.add (Peanlib.CheckedQuad.Difference.value a b) (Int.ofNat n)=Peanlib.CheckedQuad.Difference.value c d := by
  have hnat := (Peanlib.CheckedQuad.Difference.le a b c d).mp h
  let n := (b+c)-(a+d)
  refine ⟨n,witnessEq a b c d n ?_⟩
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _ hgap
  apply hgap
  intro law _
  exact law a b c d ((nleIff _ _).mpr hnat) (fun m hm => by
    have hm' : (a+d)+m=b+c := (Nat.add_right_comm a d m).trans hm
    have em : m=n := addLeftCancelCF _ _ _ (hm'.trans (addSub hnat).symm)
    exact deny (em ▸ hm))
theorem gapLT (a b c d:Nat) (h:Peanlib.CheckedQuad.Difference.value a b<Peanlib.CheckedQuad.Difference.value c d) :
    ∃ n:Nat, Int.add (Peanlib.CheckedQuad.Difference.value a b) (Int.ofNat n.succ)=Peanlib.CheckedQuad.Difference.value c d := by
  have hs := Int.add_one_le_of_lt h
  change Peanlib.CheckedQuad.Difference.value a b + Int.ofNat 1 ≤ Peanlib.CheckedQuad.Difference.value c d at hs
  rw [← Peanlib.CheckedQuad.Difference.pos 1,← Peanlib.CheckedQuad.Difference.add,Nat.add_zero] at hs
  have hn := (Peanlib.CheckedQuad.Difference.le (a+1) b c d).mp hs
  have hnat : a+d+1≤b+c := by
    rw [Nat.add_right_comm a d 1]; exact hn
  have hlt : a+d<b+c := hnat
  let n := (b+c)-(a+d+1)
  refine ⟨n,witnessEq a b c d n.succ ?_⟩
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _ hgap
  apply hgap
  intro _ law
  exact law a b c d ((nltIff _ _).mpr hlt) (fun m hm=> by
    have hm' : (a+d+1)+m=b+c := by
      calc
        (a+d+1)+m = (a+d)+(1+m) := Nat.add_assoc _ _ _
        _ = (a+d)+(m+1) := congrArg (fun z=>(a+d)+z) (Nat.add_comm 1 m)
        _ = a+(d+(m+1)) := Nat.add_assoc _ _ _
        _ = a+((m+1)+d) := congrArg (fun z=>a+z) (Nat.add_comm d (m+1))
        _ = (a+m.succ)+d := (Nat.add_assoc a (m+1) d).symm
        _ = b+c := hm
    have em : m=n := addLeftCancelCF _ _ _ (hm'.trans (addSub hnat).symm)
    exact deny (em ▸ hm))
theorem elimLE : ∀ {a b : Int}, Int.le a b → ∀ {P : Prop}, (∀ n : Nat, Int.add a (Int.ofNat n)=b → P) → P := by
  intro a b h P cont
  have hw := gapLE (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
    (by rw [reprEq,reprEq]; exact h)
  rw [reprEq,reprEq] at hw
  exact Exists.elim hw cont
theorem elimLT : ∀ {a b : Int}, Int.lt a b → ∀ {P : Prop}, (∀ n : Nat, Int.add a (Int.ofNat (Nat.succ n))=b → P) → P := by
  intro a b h P cont
  have hw := gapLT (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
    (by rw [reprEq,reprEq]; exact h)
  rw [reprEq,reprEq] at hw
  exact Exists.elim hw cont
end Peanlib.SignedGapPAHost
#print axioms Peanlib.SignedGapPAHost.gapLE
#print axioms Peanlib.SignedGapPAHost.gapLT
#print axioms Peanlib.SignedGapPAHost.elimLE
#print axioms Peanlib.SignedGapPAHost.elimLT
#print axioms Peanlib.CheckedQuad.Difference.add
#print axioms Peanlib.CheckedQuad.Difference.le
#print axioms Peanlib.CheckedQuad.Difference.eq
#print axioms Nat.add_right_comm
#print axioms Peanlib.Compare.addSub
