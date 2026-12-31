import CyclePort
namespace Peanlib.CloudSignedOrder
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteOrder Peanlib.CloudFiniteCycle
set_option linter.unusedSectionVars false
set_option linter.translateGenerateName false
universe u
@[to_additive intCastZsmul]
theorem natCastZpow {M:Type u} [DivInvMonoid M] (x:M) (n:Nat) : x^(Int.ofNat n)=x^n := by
  refine propagate (fun k=>x^(Int.ofNat k)=x^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' x).trans (pow_zero x).symm
  · intro k h;exact (DivInvMonoid.zpow_succ' k x).trans ((congrArg (fun a:M=>a*x) h).trans (pow_succ x k).symm)
@[to_additive negSuccZsmul]
theorem negSuccZpow {M:Type u} [DivInvMonoid M] (x:M) (n:Nat) : x^(Int.negSucc n)=(x^(n+1))⁻¹ :=
  (DivInvMonoid.zpow_neg' n x).trans (congrArg Inv.inv (natCastZpow x (n+1)))
section Division
variable {M:Type u} [d:DivisionMonoid M] {x:M}
local instance (priority:=4000) divMonoid : Monoid M := d.toDivInvMonoid.toMonoid
local instance (priority:=4000) divInv : Inv M := d.toDivInvMonoid.toInv
local instance (priority:=4000) divOne : One M := d.toDivInvMonoid.toMonoid.toMulOneClass.toMulOne.toOne
local instance (priority:=4000) divZPow : ZPow M := d.toDivInvMonoid.toZPow
theorem finOrderZpowIff : IsOfFinOrder x↔∃ n:Int,n≠0∧x^n=1 := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩:=finMulIff.mp h
    refine ⟨Int.ofNat n,(fun e=>Nat.ne_of_gt hn (Int.ofNat.inj e)),?_⟩
    exact (natCastZpow x n).trans he
  · intro ⟨n,hn,he⟩
    cases n with
    | ofNat k=>
      exact finMulIff.mpr ⟨k,Nat.pos_of_ne_zero (fun e=>hn (congrArg Int.ofNat e)),(natCastZpow x k).symm.trans he⟩
    | negSucc k=>
      have q: (x^(k+1))⁻¹=1 := (negSuccZpow x k).symm.trans he
      have inv1:(1:M)⁻¹=1 := d.inv_eq_of_mul 1 1 (one_mul 1)
      have eq:x^(k+1)=1 := (d.toInvolutiveInv.inv_inv _).symm.trans ((congrArg Inv.inv q).trans inv1)
      exact finMulIff.mpr ⟨k+1,Nat.succ_pos _,eq⟩
end Division
section Subtraction
variable {M:Type u} [d:SubtractionMonoid M] {x:M}
local instance (priority:=4000) subMonoid : AddMonoid M := d.toSubNegMonoid.toAddMonoid
local instance (priority:=4000) subNeg : Neg M := d.toSubNegMonoid.toNeg
local instance (priority:=4000) subZero : Zero M := d.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAddZero.toZero
local instance (priority:=4000) subZSMul : ZSMul M := d.toSubNegMonoid.toZSMul
theorem finOrderZsmulIff : IsOfFinAddOrder x↔∃ n:Int,n≠0∧n•x=0 := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩:=finAddIff.mp h
    refine ⟨Int.ofNat n,(fun e=>Nat.ne_of_gt hn (Int.ofNat.inj e)),?_⟩
    exact (intCastZsmul x n).trans he
  · intro ⟨n,hn,he⟩
    cases n with
    | ofNat k=>
      exact finAddIff.mpr ⟨k,Nat.pos_of_ne_zero (fun e=>hn (congrArg Int.ofNat e)),(intCastZsmul x k).symm.trans he⟩
    | negSucc k=>
      have q: -( (k+1)•x)=0 := (negSuccZsmul x k).symm.trans he
      have neg0:-(0:M)=0 := d.neg_eq_of_add 0 0 (zero_add 0)
      have eq:(k+1)•x=0 := (d.toInvolutiveNeg.neg_neg _).symm.trans ((congrArg Neg.neg q).trans neg0)
      exact finAddIff.mpr ⟨k+1,Nat.succ_pos _,eq⟩
end Subtraction
section Group
variable {M:Type u} [g:Group M] {x y:M}
local instance (priority:=4000) cleanMonoid : Monoid M := g.toDivInvMonoid.toMonoid
local instance (priority:=4000) cleanInv : Inv M := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanOne : One M := g.toDivInvMonoid.toMonoid.toMulOneClass.toMulOne.toOne
local instance (priority:=4000) cleanZPow : ZPow M := g.toDivInvMonoid.toZPow
theorem finZpow (h:IsOfFinOrder x) {i:Int} : IsOfFinOrder (x^i) := by
  cases i with
  | ofNat n=>rw [natCastZpow];exact finMulPow h
  | negSucc n=>rw [negSuccZpow]; exact finMulInv (finMulPow h)
theorem finZpowMember (h:IsOfFinOrder x) (hm:∃ k:Int,x^k=y) : IsOfFinOrder y := by
  obtain ⟨k,rfl⟩:=hm
  exact finZpow h
private theorem inversePow (x:M) (n:Nat) : (x^n)⁻¹=(x⁻¹)^n := by
  have q:=inverseMulPow x n
  have eq:(x⁻¹)^n=(x^n)⁻¹:=by
    calc (x⁻¹)^n=(x⁻¹)^n*1:=(mul_one _).symm
      _=(x⁻¹)^n*(x^n*(x^n)⁻¹):=congrArg (fun z:M=>(x⁻¹)^n*z) (mul_inv_cancel _).symm
      _=((x⁻¹)^n*x^n)*(x^n)⁻¹:=(mul_assoc _ _ _).symm
      _=(x^n)⁻¹:=by rw [q,one_mul]
  exact eq.symm
private theorem finiteInvNat (h:IsOfFinOrder x) : ∃ k:Nat,x⁻¹=x^k := by
  obtain ⟨n,hn,he⟩:=finMulIff.mp h
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have e:x*x^k=1:=by
      calc x*x^k=x^1*x^k:=by rw [pow_one]
        _=x^(1+k):=(powAddRecMul x 1 k).symm
        _=x^(k+1):=by rw [Nat.add_comm]
        _=1:=he
    refine ⟨k,?_⟩
    have q:=congrArg (fun z:M=>x⁻¹*z) e
    rw [←mul_assoc,inv_mul_cancel,one_mul,mul_one] at q
    exact q.symm
theorem finPowersZpowers (hx:IsOfFinOrder x) : (∃ n:Nat,x^n=y) ↔ (∃ i:Int,x^i=y) := by
  constructor
  · intro ⟨n,e⟩;exact ⟨Int.ofNat n,(natCastZpow x n).trans e⟩
  · intro ⟨i,e⟩
    cases i with
    | ofNat n=>exact ⟨n,(natCastZpow x n).symm.trans e⟩
    | negSucc n=>
      obtain ⟨k,he⟩:=finiteInvNat hx
      refine ⟨k*(n+1),?_⟩
      calc x^(k*(n+1))=(x^k)^(n+1):=powMulRecMul x k (n+1)
        _=(x⁻¹)^(n+1):=congrArg (fun v:M=>v^(n+1)) he.symm
        _=(x^(n+1))⁻¹:=(inversePow x (n+1)).symm
        _=x^(Int.negSucc n):=(negSuccZpow x n).symm
        _=y:=e
theorem injZpowIff : Function.Injective (fun n:Int=>x^n) ↔ ¬IsOfFinOrder x := by
  constructor
  · intro h fi
    obtain ⟨n,hn,e⟩:=finMulIff.mp fi
    have q:x^(Int.ofNat n)=x^(0:Int):=(natCastZpow x n).trans (e.trans (DivInvMonoid.zpow_zero' x).symm)
    exact Nat.ne_of_gt hn (Int.ofNat.inj (h q))
  · intro h a b he
    change x^a=x^b at he
    have hi:Function.Injective (fun n:Nat=>x^n):=noFinMulInjLeft.mpr h
    cases a with
    | ofNat m=>
      cases b with
      | ofNat n=>
        rw [natCastZpow,natCastZpow] at he
        exact congrArg Int.ofNat (hi he)
      | negSucc n=>
        rw [natCastZpow,negSuccZpow] at he
        have q:x^(m+(n+1))=1 := by rw [powAddRecMul,he,inv_mul_cancel]
        exact False.elim (h (finMulIff.mpr ⟨m+(n+1),Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_left (n+1) m),q⟩))
    | negSucc m=>
      cases b with
      | ofNat n=>
        rw [negSuccZpow,natCastZpow] at he
        have q:x^(n+(m+1))=1 := by rw [powAddRecMul,←he,inv_mul_cancel]
        exact False.elim (h (finMulIff.mpr ⟨n+(m+1),Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_left (m+1) n),q⟩))
      | negSucc n=>
        rw [negSuccZpow,negSuccZpow] at he
        have q:=congrArg Inv.inv he
        have v:x^(m+1)=x^(n+1):=by
          calc x^(m+1)=((x^(m+1))⁻¹)⁻¹:=(inv_inv _).symm
            _=((x^(n+1))⁻¹)⁻¹:=q
            _=x^(n+1):=inv_inv _
        exact congrArg Int.negSucc (Nat.succ.inj (hi v))
end Group
section AddGroup
variable {M:Type u} [g:AddGroup M] {x y:M}
local instance (priority:=4000) cleanAddMonoid : AddMonoid M := g.toSubNegMonoid.toAddMonoid
local instance (priority:=4000) cleanNeg : Neg M := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZero : Zero M := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAddZero.toZero
local instance (priority:=4000) cleanZSMul : ZSMul M := g.toSubNegMonoid.toZSMul
theorem finZsmul (h:IsOfFinAddOrder x) {i:Int} : IsOfFinAddOrder (i•x) := by
  cases i with
  | ofNat n=>rw [intCastZsmul];exact finAddSmul h
  | negSucc n=>rw [negSuccZsmul]; exact finAddNeg (finAddSmul h)
theorem finZsmulMember (h:IsOfFinAddOrder x) (hm:∃ k:Int,k•x=y) : IsOfFinAddOrder y := by
  obtain ⟨k,rfl⟩:=hm
  exact finZsmul h
private theorem inverseSmul (x:M) (n:Nat) : -(n•x)=n•(-x) := by
  have q:=inverseAddPow x n
  have eq:n•(-x)= -(n•x):=by
    calc n•(-x)=n•(-x)+0:=(add_zero _).symm
      _=n•(-x)+(n•x+ -(n•x)):=congrArg (fun z:M=>n•(-x)+z) (add_neg_cancel _).symm
      _=(n•(-x)+n•x)+ -(n•x):=(add_assoc _ _ _).symm
      _= -(n•x):=by rw [q,zero_add]
  exact eq.symm
private theorem finiteNegNat (h:IsOfFinAddOrder x) : ∃ k:Nat,-x=k•x := by
  obtain ⟨n,hn,he⟩:=finAddIff.mp h
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have e:x+k•x=0:=by
      calc x+k•x=1•x+k•x:=by rw [one_nsmul]
        _=(1+k)•x:=(powAddRecAdd x 1 k).symm
        _=(k+1)•x:=by rw [Nat.add_comm]
        _=0:=he
    refine ⟨k,?_⟩
    have q:=congrArg (fun z:M=>-x+z) e
    rw [←add_assoc,neg_add_cancel,zero_add,add_zero] at q
    exact q.symm
theorem finMultiplesZmultiples (hx:IsOfFinAddOrder x) : (∃ n:Nat,n•x=y) ↔ (∃ i:Int,i•x=y) := by
  constructor
  · intro ⟨n,e⟩;exact ⟨Int.ofNat n,(intCastZsmul x n).trans e⟩
  · intro ⟨i,e⟩
    cases i with
    | ofNat n=>exact ⟨n,(intCastZsmul x n).symm.trans e⟩
    | negSucc n=>
      obtain ⟨k,he⟩:=finiteNegNat hx
      refine ⟨k*(n+1),?_⟩
      calc (k*(n+1))•x=(n+1)•(k•x):=powMulRecAdd x k (n+1)
        _=(n+1)•(-x):=congrArg (fun v:M=>(n+1)•v) he.symm
        _= -((n+1)•x):=(inverseSmul x (n+1)).symm
        _=(Int.negSucc n)•x:=(negSuccZsmul x n).symm
        _=y:=e
theorem injZsmulIff : Function.Injective (fun n:Int=>n•x) ↔ ¬IsOfFinAddOrder x := by
  constructor
  · intro h fi
    obtain ⟨n,hn,e⟩:=finAddIff.mp fi
    have q:(Int.ofNat n)•x=(0:Int)•x:=(intCastZsmul x n).trans (e.trans (SubNegMonoid.zsmul_zero' x).symm)
    exact Nat.ne_of_gt hn (Int.ofNat.inj (h q))
  · intro h a b he
    change a•x=b•x at he
    have hi:Function.Injective (fun n:Nat=>n•x):=noFinAddInjLeft.mpr h
    cases a with
    | ofNat m=>
      cases b with
      | ofNat n=>
        rw [intCastZsmul,intCastZsmul] at he
        exact congrArg Int.ofNat (hi he)
      | negSucc n=>
        rw [intCastZsmul,negSuccZsmul] at he
        have q:(m+(n+1))•x=0 := by rw [powAddRecAdd,he,neg_add_cancel]
        exact False.elim (h (finAddIff.mpr ⟨m+(n+1),Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_left (n+1) m),q⟩))
    | negSucc m=>
      cases b with
      | ofNat n=>
        rw [negSuccZsmul,intCastZsmul] at he
        have q:(n+(m+1))•x=0 := by rw [powAddRecAdd,←he,neg_add_cancel]
        exact False.elim (h (finAddIff.mpr ⟨n+(m+1),Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_left (m+1) n),q⟩))
      | negSucc n=>
        rw [negSuccZsmul,negSuccZsmul] at he
        have q:=congrArg Neg.neg he
        have v:(m+1)•x=(n+1)•x:=by
          calc (m+1)•x= -(-((m+1)•x)):=(neg_neg _).symm
            _= -(-((n+1)•x)):=q
            _=(n+1)•x:=neg_neg _
        exact congrArg Int.negSucc (Nat.succ.inj (hi v))
end AddGroup
end Peanlib.CloudSignedOrder
