import FactorView
import QuadDifference
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Nat.Basic
namespace Peanlib.TinyView
open Peanlib.Compare Peanlib.ScopeListSum
abbrev A1 := ∀ n:Nat,NLe 2 n→NLt 1 n
abbrev A2 := ∀ n:Nat,NLe 2 n→n≠1
abbrev A3 := ∀ n:Nat,NLe 2 n→n≠0
abbrev SubPA (n z:Nat) := NPair (NLe 1 n→1+z=n) (NLe n 1→z=0)
abbrev A4 := ∀ n z:Nat,NLe 2 n→SubPA n z→z≠0
abbrev CovPA (m n:Nat) := NPair (NLt m n) (∀ i:Nat,NLt m i→NLt i n→False)
abbrev Cover := ∀ m n:Nat,NPair (CovPA m n→m+1=n) (m+1=n→CovPA m n)
abbrev SuccInj := ∀ m n:Nat,m+1=n+1→m=n
abbrev Half := ∀ n m k:Nat,QGraphPA n 2 k→NPair (NLe m k→NLe (2*m) n) (NLe (2*m) n→NLe m k)
abbrev DvdAnti := ∀ a b:Nat,DvdGraphPA a b→DvdGraphPA b a→a=b
abbrev PrimeOne := ∀ p:Nat,PrimePA p→NLt 1 p
abbrev Bundle := NPair A1 (NPair A2 (NPair A3 (NPair A4 (NPair Cover (NPair SuccInj (NPair Half (NPair DvdAnti (NPair PrimeOne (NPair (PrimePA 2) (PrimePA 3))))))))))
theorem intOfNatLe (m n:Nat) : Int.le (Int.ofNat m) (Int.ofNat n) ↔ m≤n := by
  have h := Peanlib.CheckedQuad.Difference.le m 0 n 0
  rw [Peanlib.CheckedQuad.Difference.pos,Peanlib.CheckedQuad.Difference.pos,Nat.add_zero,Nat.zero_add] at h
  exact h
theorem covIff (m n:Nat) : CovPA m n ↔ CovBy m n := by
  let inner : (∀ i:Nat,NLt m i→NLt i n→False) ↔ (∀ i:Nat, m < i → ¬ i < n) :=
    ⟨fun h i hm hi=>h i ((nLtIff _ _).mpr hm) ((nLtIff _ _).mpr hi),fun h i hm hi=>h i ((nLtIff _ _).mp hm) ((nLtIff _ _).mp hi)⟩
  exact nAndIff (nLtIff _ _) inner
instance covStable (m n:Nat) : Stable (CovBy m n) := ⟨fun h=>⟨Stable.take (fun no=>h fun k=>no k.1),fun _i hm hi=>h fun k=>k.2 hm hi⟩⟩
end Peanlib.TinyView
#print axioms Peanlib.TinyView.intOfNatLe
#print axioms Peanlib.TinyView.covIff
#print axioms Peanlib.TinyView.covStable


