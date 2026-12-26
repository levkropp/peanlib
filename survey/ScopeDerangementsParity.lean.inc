namespace Peanlib.ScopeDerangements
open Peanlib.ScopeListSum
abbrev ParityCert := type_of% Replay.exportedNegative

theorem evenSuccPA (c:ParityCert) (k:Nat) :
    (2*k+1)*numDerangements (2*k)=numDerangements (2*k+1)+1 := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro total rest
  apply rest k
  intro even odd
  exact bad (even _ _ (graphNative total (2*k)) (graphNative total (2*k+1)))

theorem oddSuccPA (c:ParityCert) (k:Nat) :
    numDerangements (2*k+2)=(2*k+2)*numDerangements (2*k+1)+1 := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro total rest
  apply rest k
  intro even odd
  exact bad (odd _ _ (graphNative total (2*k+1)) (graphNative total (2*k+2)))

theorem powOneNative (n:Nat) : Nat.pow 1 n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.mul_one (Nat.pow 1 n)).trans ih

theorem negOnePowerEven (n:Nat) (h:n%2=0) : Int.pow (-1) n=1 := by
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))=1
  rw [if_pos h,powOneNative]; rfl

theorem negOnePowerOdd (n:Nat) (h:n%2=1) : Int.pow (-1) n= -1 := by
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))= -1
  rw [if_neg (fun e=>Nat.noConfusion (h.symm.trans e)),powOneNative]; rfl

theorem intSubSucc (n:Nat) : Int.sub (Int.ofNat (n+1)) 1=Int.ofNat n := by
  change Int.subNatNat (n+1) 1=Int.ofNat n
  unfold Int.subNatNat
  rw [show 1-(n+1)=0 from by induction n with | zero => rfl | succ n ih => rw [Nat.sub_succ,ih]; rfl]
  rfl

theorem signedSuccPA (c:ParityCert) (n:Nat) :
    Int.ofNat (numDerangements (n+1)) =
      Int.sub (Int.mul (Int.ofNat (n+1)) (Int.ofNat (numDerangements n))) (Int.pow (-1) n) := by
  let k:=n/2
  have split : 2*k+n%2=n := Peanlib.ScopeListSum.splitNat (by decide) n
  have bound:=Nat.mod_lt n (by decide:0<2)
  cases e:n%2 with
  | zero =>
    have E : 2*k=n := (Nat.add_zero _).symm.trans (by rw [e] at split; exact split)
    have h := evenSuccPA c k
    rw [E] at h
    change Int.ofNat (numDerangements (n+1)) =
      Int.sub (Int.ofNat ((n+1)*numDerangements n)) (Int.pow (-1) n)
    rw [negOnePowerEven n e,h,intSubSucc]
  | succ j =>
    cases j with
    | zero =>
      have E:2*k+1=n := by rw [e] at split; exact split
      have h:=oddSuccPA c k
      change numDerangements (2*k+1+1)=(2*k+1+1)*numDerangements (2*k+1)+1 at h
      rw [E] at h
      change Int.ofNat (numDerangements (n+1)) =
        Int.sub (Int.ofNat ((n+1)*numDerangements n)) (Int.pow (-1) n)
      rw [negOnePowerOdd n e,h]
      rfl
    | succ j =>
      have b : j.succ.succ<2 := by rw [e] at bound; exact bound
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))) b)
end Peanlib.ScopeDerangements
