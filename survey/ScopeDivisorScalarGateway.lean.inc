namespace Peanlib.ScopeListSum

theorem dvdModClean (m n : Nat) : m∣n ↔ n%m=0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (remZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(remZero n).symm.trans e⟩
    | succ m => exact ⟨n/m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_+·) e)⟩

def cleanDvdDec (m n : Nat) : Decidable (m∣n) :=
  decidable_of_decidable_of_iff (dvdModClean m n).symm


def divisorNatList (n : Nat) : List Nat :=
  (List.range' 1 (n+1-1)).filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

def properDivisorNatList (n : Nat) : List Nat :=
  (List.range' 1 (n-1)).filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

def divisorSigma (k n : Nat) : Nat :=
  sumNat ((divisorNatList n).map (fun d=>Nat.pow d k))

end Peanlib.ScopeListSum
