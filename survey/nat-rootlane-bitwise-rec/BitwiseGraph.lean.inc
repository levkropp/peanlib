namespace Peanlib.BitwiseView
open Peanlib.ScopeListSum Peanlib.Compare

def digit (n : Nat) : Bool := decide (n%2=1)

def bitwiseFuel (f : Bool→Bool→Bool) : Nat→Nat→Nat→Nat
  | 0,_,_ => 0
  | k+1,n,m => if n=0 then if f false true=true then m else 0 else
    if m=0 then if f true false=true then n else 0 else
      let v := bitwiseFuel f k (n/2) (m/2)
      if f (digit n) (digit m)=true then v+v+1 else v+v

theorem goEq (f : Bool→Bool→Bool) (k n m : Nat) (h : bitPairMeasure ⟨n,m⟩<k) :
    WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep f) k ⟨n,m⟩ h = bitwiseFuel f k n m := by
  induction k generalizing n m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases m with
      | zero => rfl
      | succ m =>
        have hn : n.succ/2<n.succ := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n)
        have hk : n.succ/2<k := Nat.lt_of_lt_of_le hn (Nat.le_of_lt_succ h)
        let v := WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep f) k ⟨n.succ/2,m.succ/2⟩ hk
        change (if f (digit n.succ) (digit m.succ)=true then v+v+1 else v+v) = bitwiseFuel f k.succ n.succ m.succ
        rw [show v=bitwiseFuel f k (n.succ/2) (m.succ/2) from ih _ _ hk]
        rfl

theorem fuelCongr (f : Bool→Bool→Bool) (k l n m : Nat) (hk : n<k) (hl : n<l) :
    bitwiseFuel f k n m = bitwiseFuel f l n m := by
  induction k generalizing l n m with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k ih =>
    cases l with
    | zero => exact False.elim (Nat.not_lt_zero _ hl)
    | succ l =>
      cases n with
      | zero => rfl
      | succ n =>
        cases m with
        | zero => rfl
        | succ m =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n)
          have E := ih l (n.succ/2) (m.succ/2) (Nat.lt_of_lt_of_le qlt (Nat.le_of_lt_succ hk)) (Nat.lt_of_lt_of_le qlt (Nat.le_of_lt_succ hl))
          change (if f (digit n.succ) (digit m.succ)=true then bitwiseFuel f k (n.succ/2) (m.succ/2)+bitwiseFuel f k (n.succ/2) (m.succ/2)+1 else bitwiseFuel f k (n.succ/2) (m.succ/2)+bitwiseFuel f k (n.succ/2) (m.succ/2)) = (if f (digit n.succ) (digit m.succ)=true then bitwiseFuel f l (n.succ/2) (m.succ/2)+bitwiseFuel f l (n.succ/2) (m.succ/2)+1 else bitwiseFuel f l (n.succ/2) (m.succ/2)+bitwiseFuel f l (n.succ/2) (m.succ/2))
          rw [E]

theorem cleanFuel (f : Bool→Bool→Bool) (n m : Nat) : cleanNatBitwise f n m=bitwiseFuel f n.succ n m := by
  unfold cleanNatBitwise WellFounded.Nat.fix
  have h : n < WellFounded.Nat.eager (n+1) := by
    change n < (if Nat.beq (n+1) (n+1)=true then n+1 else n+1)
    cases he : Nat.beq (n+1) (n+1) <;> exact Nat.lt_succ_self n
  exact (goEq f _ _ _ h).trans (fuelCongr f _ _ n m h (Nat.lt_succ_self n))

theorem bwLeftZero (f : Bool→Bool→Bool) (m : Nat) : cleanNatBitwise f 0 m = if f false true=true then m else 0 := by rw [cleanFuel];rfl

theorem bwRightZero (f : Bool→Bool→Bool) (n : Nat) : cleanNatBitwise f n 0 = if f true false=true then n else 0 := by
  cases n with
  | zero => rw [bwLeftZero]; cases f false true <;> cases f true false <;> rfl
  | succ n => rw [cleanFuel];rfl

theorem bwStep (f : Bool→Bool→Bool) (n m : Nat) (hn : n≠0) (hm : m≠0) :
    cleanNatBitwise f n m=2*cleanNatBitwise f (n/2) (m/2)+(f (digit n) (digit m)).toNat := by
  rw [cleanFuel f n m, cleanFuel f (n/2) (m/2)]
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero hn)
  have E := fuelCongr f n (n/2).succ (n/2) (m/2) qlt (Nat.lt_succ_self _)
  change (if n=0 then if f false true=true then m else 0 else if m=0 then if f true false=true then n else 0 else if f (digit n) (digit m)=true then bitwiseFuel f n (n/2) (m/2)+bitwiseFuel f n (n/2) (m/2)+1 else bitwiseFuel f n (n/2) (m/2)+bitwiseFuel f n (n/2) (m/2)) = _
  rw [if_neg hn,if_neg hm,E]
  cases f (digit n) (digit m) <;> rw [Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one] <;> rfl
end Peanlib.BitwiseView
#print axioms Peanlib.BitwiseView.goEq
#print axioms Peanlib.BitwiseView.fuelCongr
#print axioms Peanlib.BitwiseView.cleanFuel
#print axioms Peanlib.BitwiseView.bwLeftZero
#print axioms Peanlib.BitwiseView.bwRightZero
#print axioms Peanlib.BitwiseView.bwStep
