import FiniteOrderPort
namespace Peanlib.CloudFiniteTransport
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteOrder Function
set_option linter.translateGenerateName false
universe u v
section Monoid
variable {M:Type u} [Monoid M] {x y:M}
@[to_additive mapAddRec]
theorem mapMulRec {P:Type u} {Q:Type v} [Monoid P] [Monoid Q] (f:P→*Q) (x:P) (n:Nat) : f.toFun (x^n)=(f.toFun x)^n := by
  refine propagate (fun k=>f.toFun (x^k)=(f.toFun x)^k) ?_ ?_ n
  · rw [pow_zero,pow_zero];exact f.map_one'
  · intro k ih;rw [pow_succ,pow_succ];exact (f.map_mul' _ _).trans (congrArg (fun z:Q=>z*f.toFun x) ih)
@[to_additive finAddInjective]
theorem finMulInjective {P:Type u} {Q:Type v} [Monoid P] {x:P} [Monoid Q] {f:P→*Q} (hf:Injective f.toFun) : IsOfFinOrder (f.toFun x)↔IsOfFinOrder x := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩:=finMulIff.mp h
    refine finMulIff.mpr ⟨n,hn,hf ?_⟩
    exact (mapMulRec f x n).trans (he.trans f.map_one'.symm)
  · exact homMulFinExact f
@[to_additive finAddUnit]
theorem finMulUnit {P:Type u} [Monoid P] {x:P} (hx:IsOfFinOrder x) : IsUnit x := by
  obtain ⟨n,hn,h⟩:=finMulIff.mp hx
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have r:x^k*x=1 := (pow_succ x k).symm.trans h
    have l:x*x^k=1 := by
      calc x*x^k=x^1*x^k:=by rw [pow_one]
        _=x^(1+k):=(powAddRecMul x 1 k).symm
        _=x^(k+1):=by rw [Nat.add_comm 1 k]
        _=1:=h
    exact ⟨⟨x,x^k,l,r⟩,rfl⟩
@[to_additive commuteAddNsmul]
theorem commuteMulPow (h:Commute x y) (n:Nat) : Commute x (y^n) := by
  refine propagate (fun k=>Commute x (y^k)) ?_ ?_ n
  · change x*y^0=y^0*x;rw [pow_zero,mul_one,one_mul]
  · intro k ih
    change x*y^k=y^k*x at ih
    change x*y^(k+1)=y^(k+1)*x
    rw [pow_succ,←mul_assoc,ih,mul_assoc,show x*y=y*x from h,←mul_assoc]
@[to_additive commuteAddNsmulBoth]
theorem commuteMulPowBoth (h:Commute x y) (n m:Nat) : Commute (x^n) (y^m) := by
  refine propagate (fun k=>Commute (x^k) (y^m)) ?_ ?_ n
  · change x^0*y^m=y^m*x^0;rw [pow_zero,one_mul,mul_one]
  · intro k ih
    change x^k*y^m=y^m*x^k at ih
    change x^(k+1)*y^m=y^m*x^(k+1)
    rw [pow_succ,mul_assoc,show x*y^m=y^m*x from commuteMulPow h m,←mul_assoc,ih,mul_assoc]
@[to_additive powOfCommuteAdd]
theorem powOfCommuteMul (h:Commute x y) (n:Nat) : (x*y)^n=x^n*y^n := by
  refine propagate (fun k=>(x*y)^k=x^k*y^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,mul_one]
  · intro k ih
    rw [pow_succ,ih,pow_succ,pow_succ]
    calc (x^k*y^k)*(x*y)=x^k*(y^k*(x*y)):=mul_assoc _ _ _
      _=x^k*((y^k*x)*y):=congrArg (fun a:M=>x^k*a) (mul_assoc _ _ _).symm
      _=x^k*((x*y^k)*y):=by rw [show x*y^k=y^k*x from commuteMulPow h k]
      _=(x^k*x)*(y^k*y):=by rw [mul_assoc,mul_assoc]
@[to_additive finAddCommute]
theorem finMulCommute (h:Commute x y) (hx:IsOfFinOrder x) (hy:IsOfFinOrder y) : IsOfFinOrder (x*y) := by
  obtain ⟨n,hn,he⟩:=finMulIff.mp hx
  obtain ⟨m,hm,hd⟩:=finMulIff.mp hy
  refine finMulIff.mpr ⟨n*m,Nat.mul_pos hn hm,?_⟩
  rw [powOfCommuteMul h,powMulRecMul x n m,Nat.mul_comm n m,powMulRecMul y m n,he,hd,onePowRec,onePowRec,one_mul]
@[to_additive finAddComm]
theorem finMulComm {P:Type u} [CommMonoid P] {x y:P} (hx:IsOfFinOrder x) (hy:IsOfFinOrder y):IsOfFinOrder (x*y) :=
  finMulCommute (show Commute x y from mul_comm x y) hx hy
@[to_additive finAddSubmonoid]
theorem finMulSubmonoid {H:Submonoid M} {x:H} : IsOfFinOrder (x:M)↔IsOfFinOrder x := by
  have hpow (n:Nat) : ((x^n : H):M)=(x:M)^n := by
    refine propagate (fun k=>((x^k : H):M)=(x:M)^k) ?_ ?_ n
    · rw [pow_zero,pow_zero];rfl
    · intro k ih;rw [pow_succ,pow_succ];change (x^k).val*x.val=x.val^k*x.val;rw [show (x^k).val=x.val^k from ih]
  constructor
  · intro h;obtain ⟨n,hn,he⟩:=finMulIff.mp h
    exact finMulIff.mpr ⟨n,hn,Subtype.ext ((hpow n).trans he)⟩
  · intro h;obtain ⟨n,hn,he⟩:=finMulIff.mp h
    exact finMulIff.mpr ⟨n,hn,(hpow n).symm.trans (congrArg Subtype.val he)⟩
end Monoid
section Prod
variable {P:Type u} {Q:Type v} [Monoid P] [Monoid Q] {x:P×Q} {a:P} {b:Q}
@[to_additive pairFinAdd]
def pairFinMul (x:P×Q) : Prop := ∃ n:Nat,0<n∧(fun z:P×Q=>(x.1*z.1,x.2*z.2))^[n] (1,1)=(1,1)
@[to_additive pairIterAdd]
theorem pairIterMul (x:P×Q) (n:Nat) (z:P×Q) : (fun z:P×Q=>(x.1*z.1,x.2*z.2))^[n] z=(x.1^n*z.1,x.2^n*z.2) := by
  refine propagate (fun k=>∀ z:P×Q,(fun z:P×Q=>(x.1*z.1,x.2*z.2))^[k] z=(x.1^k*z.1,x.2^k*z.2)) ?_ ?_ n z
  · intro z;change z=(x.1^0*z.1,x.2^0*z.2);rw [pow_zero,pow_zero,one_mul,one_mul]
  · intro k ih z
    change (fun z:P×Q=>(x.1*z.1,x.2*z.2))^[k] (x.1*z.1,x.2*z.2)=(x.1^(k+1)*z.1,x.2^(k+1)*z.2)
    rw [ih,pow_succ,pow_succ,mul_assoc,mul_assoc]
@[to_additive pairWitnessAdd]
theorem pairWitnessMul (x:P×Q) : pairFinMul x ↔ ∃ n:Nat,0<n∧x.1^n=1∧x.2^n=1 := by
  constructor
  · intro ⟨n,hn,he⟩
    have h:= (pairIterMul x n (1,1)).symm.trans he
    change (x.1^n*1,x.2^n*1)=((1:P),(1:Q)) at h
    rw [mul_one,mul_one] at h
    exact ⟨n,hn,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro ⟨n,hn,he,hd⟩
    refine ⟨n,hn,?_⟩
    rw [pairIterMul]
    change (x.1^n*1,x.2^n*1)=((1:P),(1:Q))
    rw [he,hd,one_mul,one_mul]
@[to_additive finAddFstCore]
theorem finMulFst (hx:pairFinMul x) : IsOfFinOrder x.1 := by
  obtain ⟨n,hn,h,_⟩:=(pairWitnessMul x).mp hx
  exact finMulIff.mpr ⟨n,hn,h⟩
@[to_additive finAddSndCore]
theorem finMulSnd (hx:pairFinMul x) : IsOfFinOrder x.2 := by
  obtain ⟨n,hn,_,h⟩:=(pairWitnessMul x).mp hx
  exact finMulIff.mpr ⟨n,hn,h⟩
@[to_additive finAddPairCore]
theorem finMulPair (ha:IsOfFinOrder a) (hb:IsOfFinOrder b) : pairFinMul (a,b) := by
  obtain ⟨n,hn,he⟩:=finMulIff.mp ha
  obtain ⟨m,hm,hd⟩:=finMulIff.mp hb
  refine (pairWitnessMul (a,b)).mpr ⟨n*m,Nat.mul_pos hn hm,?_,?_⟩
  · change a^(n*m)=1;rw [powMulRecMul,he,onePowRec]
  · change b^(n*m)=1;rw [Nat.mul_comm,powMulRecMul,hd,onePowRec]
@[to_additive finAddPairIffCore]
theorem finMulPairIff : pairFinMul x↔IsOfFinOrder x.1∧IsOfFinOrder x.2 :=
  ⟨fun h=>⟨finMulFst h,finMulSnd h⟩,fun h=>finMulPair h.1 h.2⟩
end Prod
section AddProd
variable {P:Type u} {Q:Type v} [AddMonoid P] [AddMonoid Q] {x:P×Q} {a:P} {b:Q}
theorem finAddFst (hx:pairFinAdd x) : IsOfFinAddOrder x.1 := finAddFstCore hx
theorem finAddSnd (hx:pairFinAdd x) : IsOfFinAddOrder x.2 := finAddSndCore hx
theorem finAddPair (ha:IsOfFinAddOrder a) (hb:IsOfFinAddOrder b) : pairFinAdd (a,b) := finAddPairCore ha hb
theorem finAddPairIff : pairFinAdd x↔IsOfFinAddOrder x.1∧IsOfFinAddOrder x.2 := finAddPairIffCore
end AddProd
end Peanlib.CloudFiniteTransport
