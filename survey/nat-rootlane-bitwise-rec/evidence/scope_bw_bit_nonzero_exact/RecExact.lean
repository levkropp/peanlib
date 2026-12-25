import GraphBridge
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
open Peanlib.Compare
namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.BitView
open Peanlib.Compare
theorem codeBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
theorem codeEq (a b : Bool) : (a = b) ↔ (a.toNat = b.toNat) := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h
theorem codeNot (b : Bool) : (!b).toNat = 1-b.toNat := by cases b <;> rfl
theorem codeAnd (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> rfl
theorem codeOr (a b : Bool) : (a || b).toNat = max a.toNat b.toNat := by cases a <;> cases b <;> rfl
theorem codeXor (a b : Bool) : (Bool.xor a b).toNat = (a.toNat+b.toNat)%2 := by cases a <;> cases b <;> rfl
theorem codeBit (b : Bool) (n : Nat) : Nat.bit b n = 2*n+b.toNat := by cases b <;> rfl
theorem codeDiv2 (n : Nat) : Nat.div2 n = n/2 := rfl

theorem shiftLeftPow (n k : Nat) : n <<< k = n * Nat.pow 2 k := by
  induction k generalizing n with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change (2*n) <<< k = n * (Nat.pow 2 k * 2)
    rw [ih]
    rw [Nat.mul_comm 2 n,mulAssoc n 2 (Nat.pow 2 k),Nat.mul_comm 2 (Nat.pow 2 k)]

theorem divDivPositive (n a b : Nat) (ha : 0<a) (hb : 0<b) :
    (n/a)/b = n/(a*b) := by
  let q := n/a/b
  let r := a*((n/a)%b)+n%a
  have rb : r < a*b := by
    unfold r
    have h := Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h' : a*((n/a)%b)+a ≤ a*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E : (a*b)*q+r=n := calc
    (a*b)*q+r = a*(b*q+(n/a)%b)+n%a := by
      unfold q r
      rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _ = a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _ = n := splitNat ha n
  have hpos : 0<a*b := Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hpos) (E.trans (splitNat hpos n).symm)).1

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

theorem shiftRightPow (n k : Nat) : n >>> k = n / Nat.pow 2 k := by
  induction k with
  | zero => exact (divOneClean n).symm
  | succ k ih =>
    change (n >>> k)/2 = n / (Nat.pow 2 k * 2)
    rw [ih]
    exact divDivPositive n (Nat.pow 2 k) 2 (Nat.pow_pos (by decide)) (by decide)

theorem cleanLandGoOneCode (a fuel:Nat) (h:Peanlib.ScopeListSum.bitPairMeasure ⟨1,a⟩<fuel) :
    WellFounded.Nat.fix.go Peanlib.ScopeListSum.bitPairMeasure (Peanlib.ScopeListSum.cleanBitwiseStep and) fuel ⟨1,a⟩ h =
    if a%2=1 then 1 else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel =>
    cases fuel with
    | zero => exact False.elim (Nat.lt_irrefl 1 h)
    | succ fuel =>
      cases a with
      | zero => rfl
      | succ a =>
        change (if decide ((a+1)%2=1)=true then 1 else 0)=if (a+1)%2=1 then 1 else 0
        by_cases e : (a+1)%2=1
        · rw [if_pos e,decide_eq_true e];rfl
        · rw [if_neg e,decide_eq_false e];rfl

theorem cleanLandOneCode (a:Nat) : Peanlib.ScopeListSum.cleanLand 1 a=if a%2=1 then 1 else 0 := by
  unfold Peanlib.ScopeListSum.cleanLand Peanlib.ScopeListSum.cleanNatBitwise WellFounded.Nat.fix
  exact cleanLandGoOneCode a _ _

def cleanTestBit (n i : Nat) : Bool := Peanlib.ScopeListSum.cleanLand 1 (n>>>i) != 0
def cleanBodd (n : Nat) : Bool := cleanTestBit n 0

theorem parityCases (n : Nat) : n%2=0 ∨ n%2=1 := by
  have h := Nat.mod_lt n (by decide : 0<2)
  cases e : n%2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      have bad : k.succ.succ < 2 := by simpa only [e] using h
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) bad)

theorem codeTestBit (n i : Nat) : (cleanTestBit n i).toNat = (n/Nat.pow 2 i)%2 := by
  unfold cleanTestBit
  rw [cleanLandOneCode,shiftRightPow]
  cases parityCases (n/Nat.pow 2 i) with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem codeBodd (n : Nat) : (cleanBodd n).toNat = n%2 := by
  unfold cleanBodd
  rw [codeTestBit]
  change (n/1)%2=n%2
  rw [divOneClean]

theorem fillFalse (n k : Nat) : Nat.shiftLeft' false n k = n * Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change Nat.bit false (Nat.shiftLeft' false n k) = n * (Nat.pow 2 k * 2)
    rw [codeBit,ih]
    change 2 * (n*Nat.pow 2 k) + 0 = n*(Nat.pow 2 k*2)
    rw [Nat.add_zero,Nat.mul_comm 2,mulAssoc]

theorem fillTrue (n k : Nat) : Nat.shiftLeft' true n k + 1 = (n+1)*Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one (n+1)).symm
  | succ k ih =>
    change Nat.bit true (Nat.shiftLeft' true n k) + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [codeBit]
    change 2 * Nat.shiftLeft' true n k + 1 + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [Nat.add_assoc]
    change 2 * Nat.shiftLeft' true n k + 2 = (n+1)*(Nat.pow 2 k*2)
    rw [← Nat.mul_succ]
    change 2 * (Nat.shiftLeft' true n k+1) = (n+1)*(Nat.pow 2 k*2)
    rw [ih,Nat.mul_comm 2,mulAssoc]

theorem codeFill (b : Bool) (n k : Nat) : Nat.shiftLeft' b n k = (n+b.toNat)*Nat.pow 2 k-b.toNat := by
  cases b with
  | false =>
    change Nat.shiftLeft' false n k=(n+0)*Nat.pow 2 k-0
    rw [Nat.add_zero,Nat.sub_zero,fillFalse]
  | true =>
    change Nat.shiftLeft' true n k=(n+1)*Nat.pow 2 k-1
    exact readSub ((Nat.add_comm 1 _).trans (fillTrue n k))

theorem codeShiftRight (n k : Nat) : Nat.shiftRight n k = n / Nat.pow 2 k := shiftRightPow n k
theorem codeShiftLeft (n k : Nat) : Nat.shiftLeft n k = n * Nat.pow 2 k := shiftLeftPow n k
end Peanlib.BitView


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

namespace Peanlib.BitwiseView
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitView

def digitOut (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  if n=0 then (f false true).toNat*(m%2) else if m=0 then (f true false).toNat*(n%2)
  else (f (digit n) (digit m)).toNat

theorem digitOutLeft (f : Bool→Bool→Bool) (m : Nat) : digitOut f 0 m=(f false true).toNat*(m%2) := rfl

theorem digitOutRight (f : Bool→Bool→Bool) (n : Nat) : digitOut f n 0=(f true false).toNat*(n%2) := by
  cases n with
  | zero => change (f false true).toNat*0=(f true false).toNat*0;rw [Nat.mul_zero,Nat.mul_zero]
  | succ n => rfl

theorem digitOutStep (f : Bool→Bool→Bool) (n m : Nat) (hn : n≠0) (hm : m≠0) : digitOut f n m=(f (digit n) (digit m)).toNat := by
  unfold digitOut; rw [if_neg hn,if_neg hm]

theorem bwModTwo (f : Bool→Bool→Bool) (n m : Nat) : cleanNatBitwise f n m%2=digitOut f n m := by
  by_cases hn : n=0
  · rw [hn,bwLeftZero,digitOutLeft]
    cases f false true
    · exact (Nat.zero_mul _).symm
    · exact (Nat.one_mul _).symm
  · by_cases hm : m=0
    · rw [hm,bwRightZero,digitOutRight]
      cases f true false
      · exact (Nat.zero_mul _).symm
      · exact (Nat.one_mul _).symm
    · rw [bwStep f n m hn hm,digitOutStep f n m hn hm]
      let r := (f (digit n) (digit m)).toNat
      let q := cleanNatBitwise f (n/2) (m/2)
      have rb : r<2 := Nat.succ_le_succ (codeBound _)
      exact (Peanlib.Compare.splitUnique rb (Nat.mod_lt (2*q+r) (Nat.succ_pos 1)) (Peanlib.Compare.splitNat (Nat.succ_pos 1) (2*q+r)).symm).2.symm

theorem bwDivTwo (f : Bool→Bool→Bool) (n m : Nat) (hn : n≠0) (hm : m≠0) : cleanNatBitwise f n m/2=cleanNatBitwise f (n/2) (m/2) := by
  rw [bwStep f n m hn hm]
  let r := (f (digit n) (digit m)).toNat
  let q := cleanNatBitwise f (n/2) (m/2)
  have rb : r<2 := Nat.succ_le_succ (codeBound _)
  exact (Peanlib.Compare.splitUnique rb (Nat.mod_lt (2*q+r) (Nat.succ_pos 1)) (Peanlib.Compare.splitNat (Nat.succ_pos 1) (2*q+r)).symm).1.symm

theorem shiftQuot (n k : Nat) : n/Nat.pow 2 k.succ=(n/2)/Nat.pow 2 k := by
  change n/(Nat.pow 2 k*2)=(n/2)/Nat.pow 2 k
  rw [Nat.mul_comm (Nat.pow 2 k) 2]
  exact (divDivPositive n 2 (Nat.pow 2 k) (Nat.succ_pos 1) (Nat.pow_pos (Nat.succ_pos 1))).symm

theorem zeroQuot (k : Nat) : 0/Nat.pow 2 k=0 := by
  let p := Nat.pow 2 k
  have hp : 0<p := Nat.pow_pos (Nat.succ_pos 1)
  have E : p*0+0=0 := rfl
  exact (Peanlib.Compare.splitUnique hp (Nat.mod_lt 0 hp) (E.trans (Peanlib.Compare.splitNat hp 0).symm)).1.symm

theorem bwDigits (f : Bool→Bool→Bool) (n m k : Nat) :
    (cleanNatBitwise f n m/Nat.pow 2 k)%2=digitOut f (n/Nat.pow 2 k) (m/Nat.pow 2 k) := by
  induction k generalizing n m with
  | zero =>
    change (cleanNatBitwise f n m/1)%2=digitOut f (n/1) (m/1)
    rw [divOneClean,divOneClean,divOneClean]
    exact bwModTwo f n m
  | succ k ih =>
    by_cases hn : n=0
    · rw [hn,bwLeftZero,zeroQuot,digitOutLeft]
      cases f false true
      · change (0/Nat.pow 2 k.succ)%2=0*(m/Nat.pow 2 k.succ%2);rw [zeroQuot]; exact (Nat.zero_mul _).symm
      · exact (Nat.one_mul _).symm
    · by_cases hm : m=0
      · rw [hm,bwRightZero,zeroQuot,digitOutRight]
        cases f true false
        · change (0/Nat.pow 2 k.succ)%2=0*(n/Nat.pow 2 k.succ%2);rw [zeroQuot]; exact (Nat.zero_mul _).symm
        · exact (Nat.one_mul _).symm
      · rw [shiftQuot, bwDivTwo f n m hn hm,shiftQuot,shiftQuot]
        exact ih (n/2) (m/2)
end Peanlib.BitwiseView

namespace Peanlib.BitwiseView
open Peanlib.ScopeListSum Peanlib.Compare

def BWTablePA (c00 c01 c10 c11 a b r s t : Nat) : Prop :=
  NPair (a=0 → t=c01*s) (NPair (b=0 → t=c10*r)
   (NPair (a≠0 → b≠0 → r=0 → s=0 → t=c00)
    (NPair (a≠0 → b≠0 → r=0 → s=1 → t=c01)
     (NPair (a≠0 → b≠0 → r=1 → s=0 → t=c10)
      (a≠0 → b≠0 → r=1 → s=1 → t=c11)))))

def BWGraphPA (a00 a01 a10 a11 n m z : Nat) : Prop :=
  ∀ k p a b q r s t : Nat,
    nTrace (fun _ x => x*2) k p → nQuot n p a → nQuot m p b → nQuot z p q →
      nRem a 2 r → nRem b 2 s → nRem q 2 t → BWTablePA a00 a01 a10 a11 a b r s t

theorem digitOutTable (f : Bool→Bool→Bool) (a b : Nat) :
    BWTablePA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat a b (a%2) (b%2) (digitOut f a b) := by
  unfold BWTablePA
  intro no; apply no
  · intro ha; subst a; exact digitOutLeft f b
  · intro no; apply no
    · intro hb; subst b; exact digitOutRight f a
    · intro no; apply no
      · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
      · intro no; apply no
        · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
        · intro no; apply no
          · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
          · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl

theorem bwGraphPA (powerTotal : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (f : Bool→Bool→Bool) (n m : Nat) :
    BWGraphPA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat n m (cleanNatBitwise f n m) := by
  intro k p a b q r s t hp ha hb hq hr hs ht
  have ep := (nPowerIff powerTotal 2 k p).mp hp
  subst p
  have ea := (ndivIff n _ a).mp ha
  have eb := (ndivIff m _ b).mp hb
  have eq := (ndivIff (cleanNatBitwise f n m) _ q).mp hq
  subst a; subst b; subst q
  have er := (nmodIff _ 2 r).mp hr
  have es := (nmodIff _ 2 s).mp hs
  have et := (nmodIff _ 2 t).mp ht
  subst r; subst s; subst t
  change BWTablePA _ _ _ _ (n/Nat.pow 2 k) (m/Nat.pow 2 k) _ _ ((cleanNatBitwise f n m/Nat.pow 2 k)%2)
  rw [bwDigits f n m k]
  exact digitOutTable f _ _
end Peanlib.BitwiseView

namespace Peanlib.BitwiseRec
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def BWTruthPA (a00 a01 a10 a11 r s t : Nat) : Prop :=
  NPair (r=0 → s=0 → t=a00) (NPair (r=0 → s=1 → t=a01)
    (NPair (r=1 → s=0 → t=a10) (r=1 → s=1 → t=a11)))

theorem codeTruth (f : Bool→Bool→Bool) (a b : Bool) :
    BWTruthPA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat a.toNat b.toNat (f a b).toNat := by
  unfold BWTruthPA
  intro no; apply no
  · intro ha hb; have ea := (codeEq a false).mpr ha; have eb := (codeEq b false).mpr hb; subst a; subst b; rfl
  · intro no; apply no
    · intro ha hb; have ea := (codeEq a false).mpr ha; have eb := (codeEq b true).mpr hb; subst a; subst b; rfl
    · intro no; apply no
      · intro ha hb; have ea := (codeEq a true).mpr ha; have eb := (codeEq b false).mpr hb; subst a; subst b; rfl
      · intro ha hb; have ea := (codeEq a true).mpr ha; have eb := (codeEq b true).mpr hb; subst a; subst b; rfl

end Peanlib.BitwiseRec

namespace Peanlib.BitwiseRec
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem genericNonzero (f : Bool→Bool→Bool) (a : Bool) (m : Nat) (b : Bool) (n : Nat) (hm : 2*m+a.toNat≠0) (hn : 2*n+b.toNat≠0) :
    cleanNatBitwise f (Nat.bit a m) (Nat.bit b n) = Nat.bit (f a b) (cleanNatBitwise f m n) := by
  repeat first | rewrite [codeBit]
  let z := cleanNatBitwise f m n
  let w := cleanNatBitwise f (2*m+a.toNat) (2*n+b.toNat)
  exact Replay.exportedNegative (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat m n z w a.toNat b.toNat (f a b).toNat ((nleIff _ _).mpr (codeBound a)) ((nleIff _ _).mpr (codeBound b)) ((nleIff _ _).mpr (codeBound (f a b))) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f m n) (bwGraphPA Peanlib.Checked.power_total.exportedNegative f (2*m+a.toNat) (2*n+b.toNat)) hm hn (codeTruth f a b)

theorem bitNonzero (a : Bool) (m : Nat) (H : m=0 → a=true) : 2*m+a.toNat≠0 := by
  intro e
  have hm : m=0 := by
    cases m with
    | zero => rfl
    | succ m => cases a <;> change Nat.succ _=0 at e <;> cases e
  have ha := H hm
  rw [hm,ha] at e
  cases e

theorem exactBitNonzero : ∀ {f : Bool → Bool → Bool} (a : Bool) (m : Nat) (b : Bool) (n : Nat), (m=0 → a=true) → (n=0 → b=true) → Peanlib.ScopeListSum.cleanNatBitwise f (Nat.bit a m) (Nat.bit b n) = Nat.bit (f a b) (Peanlib.ScopeListSum.cleanNatBitwise f m n) := by
  intro f a m b n ham hbn
  exact genericNonzero f a m b n (bitNonzero a m ham) (bitNonzero b n hbn)

theorem cleanBitSplit (n:Nat) : Nat.bit (cleanBodd n) (n/2)=n := by
  rw [codeBit,codeBodd]
  exact Peanlib.Compare.splitNat (Nat.succ_pos 1) n

theorem exactStep : ∀ {f : Bool → Bool → Bool} {n m : Nat}, n≠0 → m≠0 → Peanlib.ScopeListSum.cleanNatBitwise f n m = Nat.bit (f (Peanlib.BitView.cleanBodd n) (Peanlib.BitView.cleanBodd m)) (Peanlib.ScopeListSum.cleanNatBitwise f (n/2) (m/2)) := by
  intro f n m hn hm
  have en : 2*(n/2)+(cleanBodd n).toNat=n := by rw [codeBodd];exact Peanlib.Compare.splitNat (Nat.succ_pos 1) n
  have em : 2*(m/2)+(cleanBodd m).toNat=m := by rw [codeBodd];exact Peanlib.Compare.splitNat (Nat.succ_pos 1) m
  have pn : 2*(n/2)+(cleanBodd n).toNat≠0 := fun e => hn (en.symm.trans e)
  have pm : 2*(m/2)+(cleanBodd m).toNat≠0 := fun e => hm (em.symm.trans e)
  have E := genericNonzero f (cleanBodd n) (n/2) (cleanBodd m) (m/2) pn pm
  rw [cleanBitSplit n,cleanBitSplit m] at E
  exact E
end Peanlib.BitwiseRec
#print axioms Peanlib.BitwiseRec.genericNonzero
#print axioms Peanlib.BitwiseRec.exactBitNonzero
#print axioms Peanlib.BitwiseRec.exactStep
