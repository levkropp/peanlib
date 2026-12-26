namespace Peanlib.AckermannPairGrowth
open Peanlib.AckermannClean Peanlib.AckermannGraph
abbrev NLe (a b:Nat) := NEx fun k=>a+k=b
abbrev Composition :=
  ∀ m n p k t x z,NLe m p→NLe n p→Graph n k t→Graph m t x→Graph (p+2) k z→NL x z
abbrev SquareBound := ∀ m n x y,Graph m n x→Graph (m+3) n y→NLe ((x+1)*(x+1)) y
abbrev SquareComposition := ∀ m n x z,Graph m ((n+1)*(n+1)) x→Graph (m+4) n z→NL x z
abbrev PairGraph (n k x:Nat) := NP (NL n k→x=k*k+n) (NLe k n→x=n*n+n+k)
abbrev PairGrowth := ∀ m n k p x u z,NLe n p→NLe k p→PairGraph n k x→Graph m x u→Graph (m+4) p z→NL u z
abbrev Advanced := NP Composition (NP SquareBound (NP SquareComposition PairGrowth))
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem advCert (c:C) : Advanced := fun h=>c (fun _ b=>b h)
theorem nLeOfLe {a b:Nat} (h:a≤b) : NLe a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem leOfNLe {a b:Nat} (h:NLe a b) : a≤b := Decidable.byContradiction (fun no=>h (fun _k e=>no (Nat.le.intro e)))
theorem ltOfNL {a b:Nat} (h:NL a b) : a<b := leOfNLe h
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
def pairCF (n k:Nat) : Nat := if n<k then k*k+n else n*n+n+k
theorem pairGraphCF (n k:Nat) : PairGraph n k (pairCF n k) := by
  intro no
  apply no
  · intro h
    unfold pairCF
    rw [if_pos (ltOfNL h)]
  · intro h
    unfold pairCF
    rw [if_neg (Nat.not_lt_of_ge (leOfNLe h))]
theorem growthPA (c:C) (m n k:Nat) : ackCF m (pairCF n k)<ackCF (m+4) (max n k) := by
  apply Decidable.byContradiction
  intro no
  exact advCert c (fun _ r=>r (fun _ r=>r (fun _ law=>no (ltOfNL (law m n k (max n k) _ _ _ (nLeOfLe (maxLeftCF n k)) (nLeOfLe (maxRightCF n k)) (pairGraphCF n k)
    (graphNativePA (totalCert c) m (pairCF n k)) (graphNativePA (totalCert c) (m+4) (max n k)))))))
end Peanlib.AckermannPairGrowth
