import GroupPowerPort
import CleanSignedClasses
import Mathlib.Algebra.GroupWithZero.Units.Basic
namespace Peanlib.CloudGroupZeroPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
variable {G:Type u} [g:GroupWithZero G]
local instance (priority:=4000) cleanM : Monoid G := g.toMonoidWithZero.toMonoid
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanZero : Zero G := g.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero
local instance (priority:=4000) cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanZpow : ZPow G := g.toDivInvMonoid.toZPow
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid
private theorem oneNZ : (1:G)≠0 := by
  intro e
  obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
  have e0 (z:G):z=0:=by
    calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun u:G=>z*u) e
      _=0:=mul_zero z
  exact hxy ((e0 x).trans (e0 y).symm)
private theorem invNZ {a:G} (ha:a≠0) : a⁻¹≠0 := by
  intro e
  apply oneNZ (G:=G)
  exact (g.mul_inv_cancel a ha).symm.trans ((congrArg (fun z:G=>a*z) e).trans (mul_zero a))
private theorem invInv {a:G} (ha:a≠0) : (a⁻¹)⁻¹=a := by
  have e:=g.mul_inv_cancel a⁻¹ (invNZ ha)
  calc
    (a⁻¹)⁻¹=(a*a⁻¹)*(a⁻¹)⁻¹:=(by rw [g.mul_inv_cancel a ha,one_mul])
    _=a*(a⁻¹*(a⁻¹)⁻¹):=mul_assoc _ _ _
    _=a:=by rw [e,mul_one]
private theorem invCancel {a:G} (ha:a≠0) : a⁻¹*a=1 := by
  have e:=g.mul_inv_cancel a⁻¹ (invNZ ha)
  rw [invInv ha] at e;exact e
private theorem rightInvUnique {a u:G} (ha:a≠0) (h:a*u=1) : u=a⁻¹ := by
  have q:=congrArg (fun z:G=>a⁻¹*z) h
  rw [←mul_assoc,invCancel ha,one_mul,mul_one] at q
  exact q
private theorem mulNZ {a b:G} (ha:a≠0) (hb:b≠0) : a*b≠0 := by
  intro e;apply hb
  have q:=congrArg (fun z:G=>a⁻¹*z) e
  rw [←mul_assoc,invCancel ha,one_mul,mul_zero] at q
  exact q
private theorem invProd {a b:G} (ha:a≠0) (hb:b≠0) : (a*b)⁻¹=b⁻¹*a⁻¹ := by
  apply Eq.symm
  apply rightInvUnique (mulNZ ha hb)
  rw [mul_assoc a b (b⁻¹*a⁻¹),←mul_assoc b b⁻¹ a⁻¹,g.mul_inv_cancel b hb,one_mul,g.mul_inv_cancel a ha]
private theorem powNZ {a:G} (ha:a≠0) (n:Nat) : a^n≠0 := by
  refine propagate (fun k=>a^k≠0) ?_ ?_ n
  · rw [pow_zero];exact oneNZ
  · intro k ih;rw [pow_succ];exact mulNZ ih ha
private theorem zeroNatPower (n:Nat) : (0:G)^(n+1)=0 := by
  refine propagate (fun k=>(0:G)^(k+1)=0) ?_ ?_ n
  · exact pow_one 0
  · intro k ih;rw [pow_succ,ih,zero_mul]
theorem signedNZ {a:G} : ∀ n:Int,a≠0→a^n≠0 := by
  intro n h
  cases n with
  | ofNat k=>change a^(k:Int)≠0;rw [natCastZPower];exact powNZ h k
  | negSucc k=>rw [negSuccZPower];exact invNZ (powNZ h (k+1))
theorem zeroSigned : ∀ n:Int,n≠0→(0:G)^n=0 := by
  intro n h
  cases n with
  | ofNat k=>
    cases k with
    | zero=>exact False.elim (h rfl)
    | succ k=>change (0:G)^((k+1:Nat):Int)=0;rw [natCastZPower];exact zeroNatPower k
  | negSucc k=>rw [negSuccZPower,zeroNatPower,g.inv_zero]
theorem signedStep {a:G} (ha:a≠0) (n:Int) : a^(n+1)=a^n*a := by
  cases n with
  | ofNat k=>
    change a^((k+1:Nat):Int)=a^(k:Int)*a
    rw [natCastZPower,natCastZPower,pow_succ]
  | negSucc k=>
    cases k with
    | zero=>
      change a^(0:Int)=a^(Int.negSucc 0)*a
      rw [DivInvMonoid.zpow_zero',negSuccZPower,pow_one,invCancel ha]
    | succ k=>
      change a^(Int.negSucc k)=a^(Int.negSucc (k+1))*a
      rw [negSuccZPower,negSuccZPower]
      have e:a^(k+1+1)=a*a^(k+1):=leftSucc a (k+1)
      rw [e,invProd ha (powNZ ha (k+1)),mul_assoc,invCancel ha,mul_one]
private theorem subAddOne (n:Int) : Int.add (Int.sub n (Int.ofNat 1)) (Int.ofNat 1)=n := by
  change Int.add (Int.add n (Int.negSucc 0)) (Int.ofNat 1)=n
  exact (Peanlib.CleanSignedClasses.addAssocCF n (Int.negSucc 0) (Int.ofNat 1)).trans (Int.add_zero n)
theorem signedSubStep {a:G} (ha:a≠0) (n:Int) : a^(n-1)=a^n*a⁻¹ := by
  have e:=signedStep ha (n-1)
  have h : n-1+1=n := subAddOne n
  rw [h] at e
  calc
    a^(n-1)=a^(n-1)*(a*a⁻¹):=by rw [g.mul_inv_cancel a ha,mul_one]
    _=(a^(n-1)*a)*a⁻¹:=(mul_assoc _ _ _).symm
    _=a^n*a⁻¹:=congrArg (fun z:G=>z*a⁻¹) e.symm
theorem signedAdd {a:G} (ha:a≠0) (m n:Int) : a^(m+n)=a^m*a^n := by
  cases n with
  | ofNat k=>
    refine propagate (fun k=>a^(m+(k:Int))=a^m*a^(k:Int)) ?_ ?_ k
    · change a^(m+0)=a^m*a^(0:Int)
      rw [Int.add_zero,DivInvMonoid.zpow_zero',mul_one]
    · intro j ih
      have e:m+((j+1:Nat):Int)=(m+(j:Int))+1 := Peanlib.CleanSignedClasses.addAssocCF m (Int.ofNat j) (Int.ofNat 1) |>.symm
      rw [e,signedStep ha,ih,natCastZPower,natCastZPower,pow_succ,mul_assoc]
  | negSucc k=>
    refine propagate (fun k=>a^(m+Int.negSucc k)=a^m*a^(Int.negSucc k)) ?_ ?_ k
    · change a^(m-1)=a^m*a^(Int.negSucc 0)
      rw [signedSubStep ha,negSuccZPower,pow_one]
    · intro j ih
      have e:m+Int.negSucc (j+1)=(m+Int.negSucc j)-1 := by
        change m+(Int.negSucc j+Int.negSucc 0)=(m+Int.negSucc j)+Int.negSucc 0
        exact (Peanlib.CleanSignedClasses.addAssocCF m (Int.negSucc j) (Int.negSucc 0)).symm
      rw [e,signedSubStep ha,ih,mul_assoc]
      have d:Int.negSucc (j+1)=Int.negSucc j-1:=rfl
      rw [d,signedSubStep ha]
theorem signedOneAdd {a:G} (ha:a≠0) (n:Int) : a^(1+n)=a*a^n := by
  rw [signedAdd ha]
  change a^((1:Nat):Int)*a^n=a*a^n
  rw [natCastZPower,pow_one]
private theorem negPower {a:G} (ha:a≠0) (n:Int) : a^(-n)=(a^n)⁻¹ := by
  cases n with
  | ofNat k=>
    cases k with
    | zero=>
      change a^(0:Int)=(a^(0:Int))⁻¹
      rw [DivInvMonoid.zpow_zero']
      have e:=invCancel (oneNZ (G:=G))
      rw [mul_one] at e;exact e.symm
    | succ k=>change a^(Int.negSucc k)=(a^((k+1:Nat):Int))⁻¹;rw [negSuccZPower,natCastZPower]
  | negSucc k=>
    change a^((k+1:Nat):Int)=(a^(Int.negSucc k))⁻¹
    rw [negSuccZPower,natCastZPower,invInv (powNZ ha (k+1))]
theorem signedInvCancel {a:G} (n:Int) (ha:a≠0) : a^(-n)*a^n=1 := by
  rw [negPower ha]
  exact invCancel (signedNZ n ha)
local instance (priority:=4000) cleanDiv : Div G := cleanD.toDiv
private theorem oneInv : (1:G)⁻¹=1 := by
  have e:=invCancel (oneNZ (G:=G))
  rw [mul_one] at e;exact e
private theorem invNatPower {a:G} (ha:a≠0) (n:Nat) : a⁻¹^n=(a^n)⁻¹ := by
  refine propagate (fun k=>a⁻¹^k=(a^k)⁻¹) ?_ ?_ n
  · rw [pow_zero,pow_zero,oneInv]
  · intro k ih
    rw [leftSucc,pow_succ a k,ih,invProd (powNZ ha k) ha]
theorem subPower {m n:Nat} (a:G) (ha:a≠0) (h:n≤m) : a^(m-n)=a^m*(a^n)⁻¹ := by
  have hn:m-n+n=m := (Nat.add_comm _ _).trans (Peanlib.Compare.addSub h)
  have e:a^(m-n)*a^n=a^m := (addPower a (m-n) n).symm.trans (congrArg (fun t:Nat=>a^t) hn)
  calc
    a^(m-n)=a^(m-n)*(a^n*(a^n)⁻¹):=by rw [g.mul_inv_cancel _ (powNZ ha n),mul_one]
    _=(a^(m-n)*a^n)*(a^n)⁻¹:=(mul_assoc _ _ _).symm
    _=a^m*(a^n)⁻¹:=congrArg (fun z:G=>z*(a^n)⁻¹) e
theorem invSubPower {a:G} {m n:Nat} (ha:a≠0) (h:n≤m) : a⁻¹^(m-n)=(a^m)⁻¹*a^n := by
  rw [subPower a⁻¹ (invNZ ha) h,invNatPower ha,invNatPower ha,invInv (powNZ ha n)]
theorem signedSub {a:G} (ha:a≠0) (m n:Int) : a^(m-n)=a^m/a^n := by
  change a^(m+ -n)=a^m/a^n
  rw [signedAdd ha,negPower ha,g.toDivInvMonoid.div_eq_mul_inv]
theorem natCastSub {a:G} (ha:a≠0) (m n:Nat) : a^(m-n:Int)=a^m/a^n := by
  have e:=signedSub ha (m:Int) (n:Int)
  rw [natCastZPower,natCastZPower] at e;exact e
theorem natCastSubOne {a:G} (ha:a≠0) (n:Nat) : a^(n-1:Int)=a^n/a := by
  have e:=natCastSub ha n 1
  rw [pow_one] at e;exact e
theorem oneSubNatCast {a:G} (ha:a≠0) (n:Nat) : a^(1-n:Int)=a/a^n := by
  have e:=natCastSub ha 1 n
  rw [pow_one] at e;exact e
theorem signedNZIff {a:G} {n:Int} (hn:n≠0) : a^n≠0↔a≠0 :=
  ⟨fun h e=>h (e.symm ▸ zeroSigned n hn),signedNZ n⟩
end Peanlib.CloudGroupZeroPower
