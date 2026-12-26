namespace Peanlib.AckermannAdvanced
open Peanlib.AckermannClean Peanlib.AckermannGraph
abbrev NLe (a b:Nat) := NEx fun k=>a+k=b
abbrev Composition :=
  ∀ m n p k t x z,NLe m p→NLe n p→Graph n k t→Graph m t x→Graph (p+2) k z→NL x z
abbrev SquareBound := ∀ m n x y,Graph m n x→Graph (m+3) n y→NLe ((x+1)*(x+1)) y
abbrev SquareComposition := ∀ m n x z,Graph m ((n+1)*(n+1)) x→Graph (m+4) n z→NL x z
abbrev Advanced := NP Composition (NP SquareBound SquareComposition)
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem advCert (c:C) : Advanced := fun h=>c (fun _ b=>b h)
theorem nLeOfLe {a b:Nat} (h:a≤b) : NLe a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem leOfNLe {a b:Nat} (h:NLe a b) : a≤b := Decidable.byContradiction (fun no=>h (fun _k e=>no (Nat.le.intro e)))
theorem maxLeftCF (m n:Nat) : m≤max m n := by
  rw [Nat.max_def]
  by_cases h:m≤n
  · rw [if_pos h];exact h
  · rw [if_neg h]
theorem maxRightCF (m n:Nat) : n≤max m n := by
  rw [Nat.max_def]
  by_cases h:m≤n
  · rw [if_pos h]
  · rw [if_neg h];exact Nat.le_of_not_ge h
theorem powTwoCF (n:Nat) : Nat.pow n 2=n*n := by change 1*n*n=n*n;rw [Nat.one_mul]
theorem compositionPA (c:C) (m n k:Nat) : ackCF m (ackCF n k)<ackCF (max m n+2) k := by
  apply Decidable.byContradiction
  intro no
  let p:=max m n
  exact advCert c (fun law _=>no (leOfNLe (law m n p k _ _ _ (nLeOfLe (maxLeftCF m n)) (nLeOfLe (maxRightCF m n))
    (graphNativePA (totalCert c) n k) (graphNativePA (totalCert c) m (ackCF n k)) (graphNativePA (totalCert c) (p+2) k))))
theorem squareBoundPA (c:C) (m n:Nat) : Nat.pow (ackCF m n+1) 2≤ackCF (m+3) n := by
  rw [powTwoCF]
  apply Decidable.byContradiction
  intro no
  exact advCert c (fun _ r=>r (fun law _=>no (leOfNLe (law m n _ _ (graphNativePA (totalCert c) m n) (graphNativePA (totalCert c) (m+3) n)))))
theorem squareCompositionPA (c:C) (m n:Nat) : ackCF m (Nat.pow (n+1) 2)<ackCF (m+4) n := by
  rw [powTwoCF]
  apply Decidable.byContradiction
  intro no
  exact advCert c (fun _ r=>r (fun _ law=>no (leOfNLe (law m n _ _ (graphNativePA (totalCert c) m ((n+1)*(n+1))) (graphNativePA (totalCert c) (m+4) n)))))
end Peanlib.AckermannAdvanced
