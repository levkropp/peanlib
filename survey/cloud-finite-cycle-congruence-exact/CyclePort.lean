import FiniteTransportPort
namespace Peanlib.CloudFiniteCycle
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteOrder Peanlib.CloudFiniteTransport Function
set_option linter.translateGenerateName false
universe u
private theorem gap : ∀ m n:Nat,m≤n→∃ k:Nat,n=m+k
  | 0,n,_=>⟨n,(Nat.zero_add n).symm⟩
  | m+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | m+1,n+1,h=>by
    obtain ⟨k,e⟩:=gap m n (Nat.le_of_succ_le_succ h)
    exact ⟨k,(congrArg Nat.succ e).trans (Nat.succ_add m k).symm⟩
section LeftCancel
variable {M:Type u} [LeftCancelMonoid M] {x:M}
@[to_additive noFinAddInjLeft]
theorem noFinMulInjLeft : Injective (fun n:Nat=>x^n)↔¬IsOfFinOrder x := by
  refine ⟨noFinMulInjective,?_⟩
  intro hf n m h
  have sub {a b:Nat} (hle:a≤b) (he:x^a=x^b) : a=b := by
    obtain ⟨k,e⟩:=gap a b hle
    cases k with
    | zero=>rw [Nat.add_zero] at e;exact e.symm
    | succ k=>
      have hc:x^a*1=x^a*x^(k+1) := by rw [mul_one,←powAddRecMul,←e];exact he
      have eq:x^(k+1)=1:=(mul_left_cancel hc).symm
      exact False.elim (hf (finMulIff.mpr ⟨k+1,Nat.succ_pos _,eq⟩))
  cases Nat.le_total n m with
  | inl hle=>exact sub hle h
  | inr hle=>exact (sub hle h.symm).symm
end LeftCancel
section RightCancel
variable {M:Type u} [RightCancelMonoid M] {x:M}
@[to_additive noFinAddInjRight]
theorem noFinMulInjRight : Injective (fun n:Nat=>x^n)↔¬IsOfFinOrder x := by
  refine ⟨noFinMulInjective,?_⟩
  intro hf n m h
  have sub {a b:Nat} (hle:a≤b) (he:x^a=x^b) : a=b := by
    obtain ⟨k,e⟩:=gap a b hle
    cases k with
    | zero=>rw [Nat.add_zero] at e;exact e.symm
    | succ k=>
      have hc:1*x^a=x^(k+1)*x^a := by rw [one_mul,←powAddRecMul,Nat.add_comm (k+1) a,←e];exact he
      have eq:x^(k+1)=1:=(mul_right_cancel hc).symm
      exact False.elim (hf (finMulIff.mpr ⟨k+1,Nat.succ_pos _,eq⟩))
  cases Nat.le_total n m with
  | inl hle=>exact sub hle h
  | inr hle=>exact (sub hle h.symm).symm
end RightCancel
private theorem subAdd : ∀ a b:Nat,a≤b→b-a+a=b
  | 0,b,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd a b (Nat.le_of_succ_le_succ h)]
private theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans ((Nat.add_comm _ _).trans (subAdd _ _ h))
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
private theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
private theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
private theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
private theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
section Mod
variable {M:Type u} [Monoid M] {x:M} {n a b:Nat}
@[to_additive modEqSmulCore]
theorem modEqPow (h:a%n=b%n) (hx:x^n=1) : x^a=x^b := by
  cases n with
  | zero=>rw [fmModZeroCF,fmModZeroCF] at h;rw [h]
  | succ k=>
    have reduce (z:Nat) : x^z=x^(z%(k+1)) := by
      calc x^z=x^((k+1)*(z/(k+1))+z%(k+1)) := congrArg (fun a:Nat=>x^a) (fmSplitNat (Nat.succ_pos k) z).symm
           _=x^(z%(k+1)) := by rw [powAddRecMul,powMulRecMul,hx,onePowRec,one_mul]
    exact (reduce a).trans ((congrArg (fun z:Nat=>x^z) h).trans (reduce b).symm)
theorem modEqSmul {P:Type u} [AddMonoid P] {x:P} {n a b:Nat} (h:a%n=b%n) (hx:n•x=0) : a•x=b•x := modEqSmulCore h hx
end Mod
section Group
variable {M:Type u} [g:Group M] {x:M}
local instance (priority:=4000) cleanInv : Inv M := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanMonoid : Monoid M := g.toDivInvMonoid.toMonoid
local instance (priority:=4000) cleanOne : One M := g.toDivInvMonoid.toMonoid.toMulOneClass.toMulOne.toOne
theorem inverseMulPow (x:M) (n:Nat) : (x⁻¹)^n*x^n=1 := by
  have h:Commute x⁻¹ x := (inv_mul_cancel x).trans (mul_inv_cancel x).symm
  rw [←powOfCommuteMul h,inv_mul_cancel,onePowRec]
theorem finMulOfInv : IsOfFinOrder x⁻¹→IsOfFinOrder x := by
  intro h;obtain ⟨n,hn,he⟩:=finMulIff.mp h
  have q:=inverseMulPow x n
  rw [he,one_mul] at q
  exact finMulIff.mpr ⟨n,hn,q⟩
theorem finMulInv : IsOfFinOrder x→IsOfFinOrder x⁻¹ := by
  intro h;obtain ⟨n,hn,he⟩:=finMulIff.mp h
  have q:=inverseMulPow x n
  rw [he,mul_one] at q
  exact finMulIff.mpr ⟨n,hn,q⟩
theorem finMulInvIff : IsOfFinOrder x⁻¹↔IsOfFinOrder x := ⟨finMulOfInv,finMulInv⟩
end Group
section AddGroup
variable {M:Type u} [g:AddGroup M] {x:M}
local instance (priority:=4000) cleanNeg : Neg M := g.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanAddMonoid : AddMonoid M := g.toSubNegMonoid.toAddMonoid
local instance (priority:=4000) cleanZero : Zero M := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAddZero.toZero
theorem inverseAddPow (x:M) (n:Nat) : n•(-x)+n•x=0 := by
  have h:AddCommute (-x) x := (neg_add_cancel x).trans (add_neg_cancel x).symm
  rw [←powOfCommuteAdd h,neg_add_cancel,zeroSmulRec]
theorem finAddOfNeg : IsOfFinAddOrder (-x)→IsOfFinAddOrder x := by
  intro h;obtain ⟨n,hn,he⟩:=finAddIff.mp h
  have q:=inverseAddPow x n
  rw [he,zero_add] at q
  exact finAddIff.mpr ⟨n,hn,q⟩
theorem finAddNeg : IsOfFinAddOrder x→IsOfFinAddOrder (-x) := by
  intro h;obtain ⟨n,hn,he⟩:=finAddIff.mp h
  have q:=inverseAddPow x n
  rw [he,add_zero] at q
  exact finAddIff.mpr ⟨n,hn,q⟩
theorem finAddNegIff : IsOfFinAddOrder (-x)↔IsOfFinAddOrder x := ⟨finAddOfNeg,finAddNeg⟩
end AddGroup
end Peanlib.CloudFiniteCycle
