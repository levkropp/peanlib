namespace Peanlib.AckermannRank3
open Peanlib.AckermannGraph Peanlib.AckermannClean
abbrev PowGraph (A n z:Nat) := NEx fun a=>NEx fun b=>NP (Cell a b 0 1)
  (NP (∀ i x,NL i n→Cell a b i x→Cell a b i.succ (x*A)) (Cell a b n z))
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem powTotalPA (c:C) (a n:Nat) : NEx (PowGraph a n) :=
  fun h=>c (fun _ r=>r (fun aLaw _=>aLaw a n h))
theorem nlOfLt {a b:Nat} (h:a<b) : NL a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem powReadCF {A n z:Nat} (g:PowGraph A n z) : z=Nat.pow A n := by
  apply Decidable.byContradiction
  intro no
  apply g
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro h0 hs
  apply hs
  intro step last
  have atIndex (i:Nat) (hi:i≤n) : Cell a b i (Nat.pow A i) := by
    induction i with
    | zero=>exact h0
    | succ i ih=>exact step i _ (nlOfLt hi) (ih (Nat.le_of_lt hi))
  exact no (Peanlib.FinTableBase.cellUnique last (atIndex n (Nat.le_refl n)))
theorem powNativePA (c:C) (a n:Nat) : PowGraph a n (Nat.pow a n) := by
  intro deny
  exact powTotalPA c a n (fun z g=>(show PowGraph a n (Nat.pow a n) from powReadCF g ▸ g) deny)
theorem rankThreeLawPA (c:C) (n:Nat) : ackCF 3 n+3=Nat.pow 2 (n+3) :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law n _ _ (graphNativePA (totalCert c) 3 n) (powNativePA c 2 (n+3))))))
theorem rankThreePA (c:C) (n:Nat) : ackCF 3 n=Nat.pow 2 (n+3)-3 :=
  ((congrArg (fun k=>k-3) (Nat.add_comm (ackCF 3 n) 3)).trans (Peanlib.FinTableBase.undo 3 (ackCF 3 n))).symm.trans (congrArg (fun k=>k-3) (rankThreeLawPA c n))
end Peanlib.AckermannRank3
