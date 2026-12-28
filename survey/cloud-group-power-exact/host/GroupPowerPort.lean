-- Independently stock-checked group-power candidates; only the 38 listed in the ledger receive credit.
import PowOrderResidual
import GraphHost
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Basic
namespace Peanlib.CloudGroupPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudPowOrderResidual Peanlib.Compare
universe u
set_option linter.unusedSectionVars false

section Monoid
variable {M : Type u} [Monoid M]
theorem leftSucc (a : M) : ∀ n : Nat, a^(n+1)=a*a^n := powSuccLeftCF a
theorem powerSwap (a : M) (n : Nat) : a^n*a=a*a^n :=
  (pow_succ a n).symm.trans (leftSucc a n)
theorem onePower : ∀ n : Nat, (1:M)^n=1 := by
  intro n
  refine propagate (fun n => (1:M)^n=1) (pow_zero _) ?_ n
  intro k h; rw [pow_succ,h,mul_one]
theorem addPower (a : M) (m : Nat) : ∀ n : Nat, a^(m+n)=a^m*a^n := by
  intro n
  refine propagate (fun k => a^(m+k)=a^m*a^k) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k h
    rw [Nat.add_succ,pow_succ a (m+k),h,pow_succ a k,mul_assoc]
theorem commutePowers (a : M) (m n : Nat) : a^m*a^n=a^n*a^m := by
  rw [←addPower,←addPower,Nat.add_comm]
theorem mulPower (a : M) (m : Nat) : ∀ n : Nat, a^(m*n)=(a^m)^n := by
  intro n
  refine propagate (fun k => a^(m*k)=(a^m)^k) ?_ ?_ n
  · rw [Nat.mul_zero,pow_zero,pow_zero]
  · intro k h
    rw [Nat.mul_succ,addPower,h,pow_succ]
theorem mulPowerReverse (a : M) (m n : Nat) : a^(m*n)=(a^n)^m := by
  rw [Nat.mul_comm]; exact mulPower a n m
theorem nestedPower (a : M) (m n : Nat) : (a^m)^n=(a^n)^m :=
  (mulPower a m n).symm.trans (mulPowerReverse a m n)
theorem rotatePower (a b : M) (n : Nat) : (a*b)^n*a=a*(b*a)^n := by
  refine propagate (fun k => (a*b)^k*a=a*(b*a)^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,one_mul,mul_one]
  · intro k h
    calc
      (a*b)^k.succ*a = ((a*b)^k*(a*b))*a := congrArg (fun x=>x*a) (pow_succ (a*b) k)
      _ = ((a*b)^k*a)*(b*a) := by rw [←mul_assoc ((a*b)^k) a b,mul_assoc ((a*b)^k*a) b a]
      _ = (a*(b*a)^k)*(b*a) := congrArg (fun x=>x*(b*a)) h
      _ = a*(b*a)^k.succ := by rw [pow_succ,mul_assoc]
theorem powProductComplement (a : M) {m n : Nat} (h : m≤n) :
    a^m*a^(n-m)=a^n := by
  rw [←addPower,Nat.add_comm,Nat.sub_add_cancel h]
theorem powComplementProduct (a : M) {m n : Nat} (h : m≤n) :
    a^(n-m)*a^m=a^n := by
  rw [←addPower,Nat.sub_add_cancel h]
theorem powPredLeft {n : Nat} (hn : n≠0) (a : M) : a*a^(n-1)=a^n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n => exact (leftSucc a n).symm
theorem powPredRight {n : Nat} (hn : n≠0) (a : M) : a^(n-1)*a=a^n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n => exact (pow_succ a n).symm
theorem powPeriod {a : M} {n : Nat} (m : Nat) (ha : a^n=1) :
    a^m=a^(m%n) := by
  cases n with
  | zero => rw [modZero]
  | succ n =>
    have h := splitNat (Nat.succ_pos n) m
    calc
      a^m = a^(n.succ*(m/n.succ)+m%n.succ) := congrArg (fun k : Nat => a^k) h.symm
      _ = (a^n.succ)^(m/n.succ)*a^(m%n.succ) := by rw [addPower,mulPower]
      _ = a^(m%n.succ) := by rw [ha,onePower,one_mul]
theorem productOnePower {a b : M} : ∀ n : Nat, a*b=1 → a^n*b^n=1 := by
  intro n h
  refine propagate (fun k => a^k*b^k=1) ?_ ?_ n
  · rw [pow_zero,pow_zero,one_mul]
  · intro k ih
    calc
      a^k.succ*b^k.succ = (a^k*a)*(b*b^k) := by rw [pow_succ a k,leftSucc b k]
      _ = a^k*(a*b)*b^k := by rw [mul_assoc,←mul_assoc a b,←mul_assoc]
      _ = 1 := by rw [h,mul_one,ih]
end Monoid

section Commute
variable {M : Type u} [Monoid M]
theorem commuteRight {a b : M} (h : Commute a b) (n : Nat) : Commute a (b^n) := by
  change a*b=b*a at h
  change a*b^n=b^n*a
  refine propagate (fun k => a*b^k=b^k*a) ?_ ?_ n
  · rw [pow_zero,mul_one,one_mul]
  · intro k e
    calc
      a*b^k.succ = (a*b^k)*b := by rw [pow_succ,mul_assoc]
      _ = (b^k*a)*b := congrArg (fun x=>x*b) e
      _ = b^k*(b*a) := by rw [mul_assoc,h]
      _ = b^k.succ*a := by rw [pow_succ,mul_assoc]
theorem commuteLeft {a b : M} (h : Commute a b) (n : Nat) : Commute (a^n) b :=
  (commuteRight h.symm n).symm
theorem commuteBoth {a b : M} (h : Commute a b) (m n : Nat) : Commute (a^m) (b^n) :=
  commuteRight (commuteLeft h m) n
theorem commuteSelfRight (a : M) (n : Nat) : Commute a (a^n) :=
  commuteRight (show Commute a a from rfl) n
theorem commuteSelfLeft (a : M) (n : Nat) : Commute (a^n) a :=
  commuteLeft (show Commute a a from rfl) n
theorem commuteSelfBoth (a : M) (m n : Nat) : Commute (a^m) (a^n) :=
  commuteBoth (show Commute a a from rfl) m n
theorem commuteProductPower {a b : M} (h : Commute a b) :
    ∀ n : Nat, (a*b)^n=a^n*b^n := by
  intro n
  refine propagate (fun k => (a*b)^k=a^k*b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,one_mul]
  · intro k e
    have c : b^k*a=a*b^k := (commuteRight h k).symm
    calc
      (a*b)^k.succ = (a^k*b^k)*(a*b) := by rw [pow_succ,e]
      _ = a^k*(b^k*a)*b := by rw [mul_assoc,←mul_assoc (b^k),←mul_assoc]
      _ = (a^k*a)*(b^k*b) := by rw [c,mul_assoc,mul_assoc,mul_assoc]
      _ = a^k.succ*b^k.succ := by rw [pow_succ,pow_succ]
end Commute
theorem commutativeProductPower {M : Type u} [CommMonoid M] (a b : M) :
    ∀ n : Nat, (a*b)^n=a^n*b^n :=
  commuteProductPower (show Commute a b from mul_comm _ _)

section DivInv
variable {G : Type u} [DivInvMonoid G]
theorem natCastZPower (a : G) : ∀ n : Nat, a^(n:Int)=a^n := by
  intro n
  refine propagate (fun k => a^(k:Int)=a^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' a).trans (pow_zero a).symm
  · intro k h
    exact (DivInvMonoid.zpow_succ' k a).trans ((congrArg (fun x=>x*a) h).trans (pow_succ a k).symm)
theorem ofNatZPower (a : G) (n : Nat) : a^(ofNat(n):Int)=a^OfNat.ofNat n := natCastZPower a n
theorem negSuccZPower (a : G) (n : Nat) : a^(Int.negSucc n)=(a^(n+1))⁻¹ := by
  exact (DivInvMonoid.zpow_neg' n a).trans (congrArg Inv.inv (natCastZPower a n.succ))
theorem negNatPosZPower (a : G) : ∀ {n : Nat}, 0<n → a^(-(n:Int))=(a^n)⁻¹ := by
  intro n h; cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k => exact negSuccZPower a k
end DivInv

section DivisionMonoid
variable {G : Type u} [d : DivisionMonoid G]
local instance cleanDivInv : DivInvMonoid G := d.toDivInvMonoid
local instance cleanInv : Inv G := d.toDivInvMonoid.toInv
private theorem invOneCF : (1:G)⁻¹=1 := d.inv_eq_of_mul 1 1 (one_mul _)
private theorem invInvCF (a : G) : a⁻¹⁻¹=a := d.toInvolutiveInv.inv_inv a
theorem invPower (a : G) : ∀ n : Nat, a⁻¹^n=(a^n)⁻¹ := by
  intro n
  refine propagate (fun k => a⁻¹^k=(a^k)⁻¹) ?_ ?_ n
  · rw [pow_zero,pow_zero,invOneCF]
  · intro k h; rw [leftSucc a⁻¹ k,pow_succ a k,h,d.mul_inv_rev]
theorem oneZPower : ∀ n : Int, (1:G)^n=1 := by
  intro n; cases n with
  | ofNat k =>
    change (1:G)^(k:Int)=1
    rw [natCastZPower,onePower]
  | negSucc k => rw [negSuccZPower,onePower,invOneCF]
theorem negExponent (a : G) : ∀ n : Int, a^(-n)=(a^n)⁻¹ := by
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change a^(0:Int)=(a^(0:Int))⁻¹
      rw [DivInvMonoid.zpow_zero',invOneCF]
    | succ n =>
      change a^(Int.negSucc n)=(a^(n.succ:Int))⁻¹
      exact DivInvMonoid.zpow_neg' n a
  | negSucc n =>
    change a^(n.succ:Int)=(a^(Int.negSucc n))⁻¹
    rw [negSuccZPower,natCastZPower,invInvCF]
theorem inverseZPower (a : G) : ∀ n : Int, a⁻¹^n=(a^n)⁻¹ := by
  intro n; cases n with
  | ofNat k =>
    change a⁻¹^(k:Int)=(a^(k:Int))⁻¹
    rw [natCastZPower,natCastZPower,invPower]
  | negSucc k => rw [negSuccZPower,negSuccZPower,invPower]
theorem inverseZPowerNeg (a : G) (n : Int) : a⁻¹^n=a^(-n) :=
  (inverseZPower a n).trans (negExponent a n).symm
theorem divOnePower (a : G) (n : Nat) : (1/a)^n=1/a^n := by
  rw [d.toDivInvMonoid.div_eq_mul_inv,d.toDivInvMonoid.div_eq_mul_inv,one_mul,one_mul,invPower]
theorem divOneZPower (a : G) (n : Int) : (1/a)^n=1/a^n := by
  rw [d.toDivInvMonoid.div_eq_mul_inv,d.toDivInvMonoid.div_eq_mul_inv,one_mul,one_mul,inverseZPower]
theorem commuteProductZPower {a b : G} (h : Commute a b) :
    ∀ n : Int, (a*b)^n=a^n*b^n := by
  intro n; cases n with
  | ofNat k =>
    change (a*b)^(k:Int)=a^(k:Int)*b^(k:Int)
    rw [natCastZPower,natCastZPower,natCastZPower,commuteProductPower h]
  | negSucc k =>
    rw [negSuccZPower,negSuccZPower,negSuccZPower,commuteProductPower h]
    have e : a^k.succ*b^k.succ=b^k.succ*a^k.succ := commuteBoth h _ _
    rw [e,d.mul_inv_rev]
end DivisionMonoid
section AddMonoid
variable {M : Type u} [AddMonoid M]
theorem scalarSuccLeft (a : M) (n : Nat) : n.succ • a=a+n • a := by
  refine propagate (fun k => k.succ • a=a+k • a) ?_ ?_ n
  · rw [succ_nsmul,zero_nsmul,zero_add,add_zero]
  · intro k h
    calc
      k.succ.succ • a = k.succ • a+a := succ_nsmul a k.succ
      _ = (a+k • a)+a := congrArg (fun x=>x+a) h
      _ = a+(k • a+a) := add_assoc _ _ _
      _ = a+k.succ • a := congrArg (fun x=>a+x) (succ_nsmul a k).symm
theorem addScalar (a : M) (m : Nat) : ∀ n : Nat, (m+n) • a=m • a+n • a := by
  intro n
  refine propagate (fun k => (m+k) • a=m • a+k • a) ?_ ?_ n
  · rw [Nat.add_zero,zero_nsmul,add_zero]
  · intro k h
    rw [Nat.add_succ,succ_nsmul a (m+k),h,succ_nsmul a k,add_assoc]
theorem scalarCommute (a : M) (m n : Nat) : m • a+n • a=n • a+m • a := by
  rw [←addScalar,←addScalar,Nat.add_comm]
theorem addScalarSwap (a : M) (n : Nat) : n • a+a=a+n • a :=
  (succ_nsmul a n).symm.trans (scalarSuccLeft a n)
theorem rotateScalar (a b : M) (n : Nat) :
    n • (a+b)+a=a+n • (b+a) := by
  refine propagate (fun k => k • (a+b)+a=a+k • (b+a)) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,zero_add,add_zero]
  · intro k h
    calc
      k.succ • (a+b)+a = (k • (a+b)+(a+b))+a := congrArg (fun x=>x+a) (succ_nsmul (a+b) k)
      _ = (k • (a+b)+a)+(b+a) := by rw [←add_assoc (k • (a+b)) a b,add_assoc (k • (a+b)+a) b a]
      _ = (a+k • (b+a))+(b+a) := congrArg (fun x=>x+(b+a)) h
      _ = a+k.succ • (b+a) := by rw [succ_nsmul,add_assoc]
theorem addCommuteRight {a b : M} (h : AddCommute a b) (n : Nat) : AddCommute a (n • b) := by
  change a+b=b+a at h
  change a+n • b=n • b+a
  refine propagate (fun k => a+k • b=k • b+a) ?_ ?_ n
  · rw [zero_nsmul,add_zero,zero_add]
  · intro k e
    calc
      a+k.succ • b = (a+k • b)+b := by rw [succ_nsmul,add_assoc]
      _ = (k • b+a)+b := congrArg (fun x=>x+b) e
      _ = k • b+(b+a) := by rw [add_assoc,h]
      _ = k.succ • b+a := by rw [succ_nsmul,add_assoc]
theorem addCommuteLeft {a b : M} (h : AddCommute a b) (n : Nat) : AddCommute (n • a) b :=
  (addCommuteRight h.symm n).symm
theorem addCommuteBoth {a b : M} (h : AddCommute a b) (m n : Nat) : AddCommute (m • a) (n • b) :=
  addCommuteRight (addCommuteLeft h m) n
theorem addCommuteSelfRight (a : M) (n : Nat) : AddCommute a (n • a) :=
  addCommuteRight (show AddCommute a a from rfl) n
theorem addCommuteSelfLeft (a : M) (n : Nat) : AddCommute (n • a) a :=
  addCommuteLeft (show AddCommute a a from rfl) n
theorem addCommuteSelfBoth (a : M) (m n : Nat) : AddCommute (m • a) (n • a) :=
  addCommuteBoth (show AddCommute a a from rfl) m n
theorem addCommuteSumScalar {a b : M} (h : AddCommute a b) :
    ∀ n : Nat, n • (a+b)=n • a+n • b := by
  intro n
  refine propagate (fun k => k • (a+b)=k • a+k • b) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,zero_nsmul,zero_add]
  · intro k e
    have c : k • b+a=a+k • b := (addCommuteRight h k).symm
    calc
      k.succ • (a+b) = (k • a+k • b)+(a+b) := by rw [succ_nsmul,e]
      _ = k • a+(k • b+a)+b := by rw [add_assoc,←add_assoc (k • b),←add_assoc]
      _ = (k • a+a)+(k • b+b) := by rw [c,add_assoc,add_assoc,add_assoc]
      _ = k.succ • a+k.succ • b := by rw [succ_nsmul,succ_nsmul]
theorem sumScalarEqZero {a b : M} : ∀ n : Nat, a+b=0 → n • a+n • b=0 := by
  intro n h
  refine propagate (fun k => k • a+k • b=0) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,zero_add]
  · intro k ih
    calc
      k.succ • a+k.succ • b = (k • a+a)+(b+k • b) := by rw [succ_nsmul a k,scalarSuccLeft b k]
      _ = k • a+(a+b)+k • b := by rw [add_assoc,←add_assoc a b,←add_assoc]
      _ = 0 := by rw [h,add_zero,ih]
end AddMonoid

section SubNegMonoid
variable {G : Type u} [s : SubNegMonoid G]
theorem natCastScalar (a : G) : ∀ n : Nat, (n:Int) • a=n • a := by
  intro n
  refine propagate (fun k => (k:Int) • a=k • a) ?_ ?_ n
  · exact (s.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k h
    exact (s.zsmul_succ' k a).trans ((congrArg (fun x=>x+a) h).trans (succ_nsmul a k).symm)
theorem negSuccScalar (a : G) (n : Nat) : Int.negSucc n • a = -((n+1) • a) :=
  (s.zsmul_neg' n a).trans (congrArg Neg.neg (natCastScalar a n.succ))
theorem negNatPosScalar (a : G) : ∀ {n : Nat}, 0<n → (-(n:Int)) • a = -(n • a) := by
  intro n h; cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k => exact negSuccScalar a k
end SubNegMonoid
section Subtraction
variable {G : Type u} [s : SubtractionMonoid G]
local instance cleanSubNeg : SubNegMonoid G := s.toSubNegMonoid
local instance cleanNeg : Neg G := s.toSubNegMonoid.toNeg
private theorem negZeroCF : -(0:G)=0 := s.neg_eq_of_add 0 0 (zero_add _)
private theorem negNegCF (a : G) : - -a=a := s.toInvolutiveNeg.neg_neg a
theorem negScalar (a : G) : ∀ n : Nat, n • (-a)= -(n • a) := by
  intro n
  refine propagate (fun k => k • (-a)= -(k • a)) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul,negZeroCF]
  · intro k h;rw [scalarSuccLeft (-a) k,succ_nsmul a k,h,s.neg_add_rev]
end Subtraction

section Group
variable {G : Type u} [Group G]
theorem commuteZRight {a b : G} (h : Commute a b) (n : Int) : Commute a (b^n) := by
  cases n with
  | ofNat k =>
    change Commute a (b^(k:Int))
    rw [natCastZPower]; exact commuteRight h k
  | negSucc k => rw [negSuccZPower]; exact (commuteRight h k.succ).inv_right
theorem commuteZLeft {a b : G} (h : Commute a b) (n : Int) : Commute (a^n) b :=
  (commuteZRight h.symm n).symm
theorem commuteZBoth {a b : G} (h : Commute a b) (m n : Int) : Commute (a^m) (b^n) :=
  commuteZRight (commuteZLeft h m) n
theorem commuteZSelfRight (a : G) (n : Int) : Commute a (a^n) :=
  commuteZRight (show Commute a a from rfl) n
theorem commuteZSelfLeft (a : G) (n : Int) : Commute (a^n) a :=
  commuteZLeft (show Commute a a from rfl) n
theorem commuteZSelfBoth (a : G) (m n : Int) : Commute (a^m) (a^n) :=
  commuteZBoth (show Commute a a from rfl) m n
theorem invPowComm (a : G) (m n : Nat) : a⁻¹^m*a^n=a^n*a⁻¹^m :=
  commuteBoth ((show Commute a a from rfl).inv_left) m n
theorem powSubtract (a : G) {m n : Nat} (h : n≤m) : a^(m-n)=a^m*(a^n)⁻¹ := by
  have E := powComplementProduct a h
  exact eq_mul_inv_of_mul_eq E
theorem invPowSubtract (a : G) {m n : Nat} (h : n≤m) :
    a⁻¹^(m-n)=(a^m)⁻¹*a^n := by
  rw [powSubtract a⁻¹ h,invPower,invPower,inv_inv]
end Group
end Peanlib.CloudGroupPower
