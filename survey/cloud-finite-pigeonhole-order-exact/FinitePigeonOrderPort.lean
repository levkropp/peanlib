import GroupedPort
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudFinitePigeonOrder
open Peanlib.FinTable Function
universe u v
set_option maxHeartbeats 0

private theorem finExOrNot (n:Nat) (p:Fin n→Prop) (d:∀ i,p i∨¬p i) : (∃ i,p i)∨¬(∃ i,p i) := by
  induction n with
  | zero => exact .inr (fun ⟨i,_⟩=>Fin.elim0 i)
  | succ n ih =>
    obtain h0|h0:=d ⟨0,Nat.succ_pos n⟩
    · exact .inl ⟨⟨0,Nat.succ_pos n⟩,h0⟩
    · obtain h|h:=ih (fun i=>p i.succ) (fun i=>d i.succ)
      · obtain ⟨i,hi⟩:=h;exact .inl ⟨i.succ,hi⟩
      · refine .inr ?_
        intro ⟨i,hi⟩
        cases i with
        | mk v hv =>
          cases v with
          | zero => exact h0 hi
          | succ v => exact h ⟨⟨v,Nat.lt_of_succ_lt_succ hv⟩,hi⟩

private theorem collision {m n:Nat} (f:Fin m→Fin n) (h:n<m) : ∃ i j, i≠j ∧ f i=f j := by
  let p := fun i:Fin m=>∃ j:Fin m,i≠j ∧ f i=f j
  have d : ∀ i,p i∨¬p i := by
    intro i
    exact finExOrNot m (fun j=>i≠j∧f i=f j) (fun j=>match (inferInstance:Decidable (i≠j∧f i=f j)) with
      | isTrue h=>Or.inl h | isFalse h=>Or.inr h)
  obtain hh|hh:=finExOrNot m p d
  · exact hh
  · have hf : Injective f := by
      intro i j he
      exact Decidable.byContradiction (fun no=>hh ⟨i,j,no,he⟩)
    exact False.elim (Nat.not_le_of_gt h (leOfInjective Replay.exportedNegative f hf))

private theorem orderCollision {G:Type u} (e:G≃Fin n) (f:Nat→G) : ∃ i j:Nat, i<j∧f i=f j := by
  obtain ⟨i,j,hne,he⟩:=collision (fun i:Fin (n+1)=>e.toFun (f i.val)) (Nat.lt_succ_self n)
  have q : f i.val=f j.val := (e.left_inv _).symm.trans ((congrArg e.invFun he).trans (e.left_inv _))
  have neq : i.val≠j.val := fun h=>hne (Fin.ext h)
  obtain h|h:=Nat.lt_or_gt_of_ne neq
  · exact ⟨i.val,j.val,h,q⟩
  · exact ⟨j.val,i.val,h,q.symm⟩

section Mul
variable {G:Type u} [g:LeftCancelMonoid G] [f:Finite G]
local instance (priority:=4000) cleanM : Monoid G := g.toMonoid
local instance (priority:=4000) cleanMul : Mul G := cleanM.toMulOneClass.toMul
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanPow : Pow G Nat := @NPow.toPow G cleanM.toNPow
omit f in
private theorem iterPow (x:G) (n:Nat) (y:G) : (x*·)^[n] y=x^n*y := by
  induction n generalizing y with
  | zero => change y=x^0*y;rw [pow_zero,one_mul]
  | succ k ih =>
    change (x*·)^[k] (x*y)=x^(k+1)*y
    rw [ih,pow_succ,mul_assoc]
omit f in
private theorem expAdd (x:G) (a b:Nat) : x^(Nat.add a b)=x^a*x^b := by
  induction b with
  | zero => change x^a=x^a*x^0;rw [pow_zero,mul_one]
  | succ k ih =>
    change x^(Nat.add a k).succ=x^a*x^k.succ
    rw [pow_succ,ih,pow_succ,mul_assoc]
theorem finitePower (x:G) : ∃ n:Nat,0<n∧x^n=1 := by
  obtain ⟨e⟩:=f
  obtain ⟨i,j,hij,h⟩:=orderCollision e (fun k:Nat=>x^k)
  obtain ⟨k,hk⟩:=Nat.le.dest hij
  have hj : Nat.add i k.succ=j := (Nat.add_succ i k).trans ((Nat.succ_add i k).symm.trans hk)
  have he : x^i*x^k.succ=x^i*1 := by
    rw [←expAdd,hj,mul_one];exact h.symm
  have hx : x^k.succ=1 := g.mul_left_cancel _ he
  exact ⟨k.succ,Nat.succ_pos k,hx⟩
theorem finiteOrder (x:G) : IsOfFinOrder x := by
  obtain ⟨n,hn,hx⟩:=finitePower x
  refine ⟨n,hn,?_⟩
  change (x*·)^[n] 1=1
  rw [iterPow,mul_one,hx]
end Mul

section Add
variable {G:Type u} [g:AddLeftCancelMonoid G] [f:Finite G]
local instance (priority:=4000) cleanMA : AddMonoid G := g.toAddMonoid
local instance (priority:=4000) cleanAdd : Add G := cleanMA.toAddZeroClass.toAdd
local instance (priority:=4000) cleanZero : Zero G := cleanMA.toAddZeroClass.toZero
local instance (priority:=4000) cleanSMul : SMul Nat G := @NSMul.toSMul G cleanMA.toNSMul
omit f in
private theorem iterSMul (x:G) (n:Nat) (y:G) : (x+·)^[n] y=n•x+y := by
  induction n generalizing y with
  | zero => change y=0•x+y;rw [cleanMA.nsmul_zero,zero_add]
  | succ k ih =>
    change (x+·)^[k] (x+y)=k.succ•x+y
    rw [ih,cleanMA.nsmul_succ,add_assoc]
omit f in
private theorem expAddA (x:G) (a b:Nat) : (Nat.add a b)•x=a•x+b•x := by
  induction b with
  | zero => change a•x=a•x+0•x;rw [cleanMA.nsmul_zero,add_zero]
  | succ k ih =>
    change (Nat.add a k).succ•x=a•x+k.succ•x
    rw [cleanMA.nsmul_succ,ih,cleanMA.nsmul_succ,add_assoc]
theorem finiteAddPower (x:G) : ∃ n:Nat,0<n∧n•x=0 := by
  obtain ⟨e⟩:=f
  obtain ⟨i,j,hij,h⟩:=orderCollision e (fun k:Nat=>k•x)
  obtain ⟨k,hk⟩:=Nat.le.dest hij
  have hj : Nat.add i k.succ=j := (Nat.add_succ i k).trans ((Nat.succ_add i k).symm.trans hk)
  have he : i•x+k.succ•x=i•x+0 := by
    rw [←expAddA,hj,add_zero];exact h.symm
  have hx : k.succ•x=0 := g.add_left_cancel _ he
  exact ⟨k.succ,Nat.succ_pos k,hx⟩
theorem finiteAddOrder (x:G) : IsOfFinAddOrder x := by
  obtain ⟨n,hn,hx⟩:=finiteAddPower x
  refine ⟨n,hn,?_⟩
  change (x+·)^[n] 0=0
  rw [iterSMul,add_zero,hx]
end Add

section Group
variable {G:Type u} [g:Group G] [f:Finite G]
local instance (priority:=4000) cleanGD : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) cleanGM : Monoid G := cleanGD.toMonoid
local instance (priority:=4000) cleanGOne : One G := cleanGM.toMulOneClass.toOne
local instance (priority:=4000) cleanGMul : Mul G := cleanGM.toMulOneClass.toMul
local instance (priority:=4000) cleanGInv : Inv G := cleanGD.toInv
local instance (priority:=4000) cleanGZPow : Pow G Int := @ZPow.toPow G cleanGD.toZPow
local instance (priority:=4000) cleanGNPow : Pow G Nat := @NPow.toPow G cleanGM.toNPow
local instance (priority:=4000) cleanLC : LeftCancelMonoid G where
  toMonoid := cleanGM
  mul_left_cancel a b c h := by
    have q:=congrArg (fun z:G=>a⁻¹*z) h
    rw [←mul_assoc,g.inv_mul_cancel,one_mul,←mul_assoc,g.inv_mul_cancel,one_mul] at q
    exact q
theorem existsZPower (x:G) : ∃ i:Int, ∃ (_ : i≠0),x^i=1 := by
  obtain ⟨n,hn,hx⟩:=finitePower x
  refine ⟨Int.ofNat n,?_,?_⟩
  · intro e;exact Nat.ne_of_gt hn (Int.ofNat.inj e)
  · have hz (k:Nat) : x^(Int.ofNat k)=x^k := by
      induction k with
      | zero=>exact (cleanGD.zpow_zero' x).trans (cleanGM.npow_zero x).symm
      | succ k ih=>exact (cleanGD.zpow_succ' k x).trans ((congrArg (fun z:G=>z*x) ih).trans (cleanGM.npow_succ k x).symm)
    exact (hz n).trans hx

omit f in
private theorem powSuccLeft (x:G) (n:Nat) : x^n.succ=x*x^n := by
  induction n with
  | zero=>rw [cleanGM.npow_succ,cleanGM.npow_zero,one_mul,mul_one]
  | succ k ih=>exact (cleanGM.npow_succ k.succ x).trans ((congrArg (fun z:G=>z*x) ih).trans ((mul_assoc x (x^k) x).trans (congrArg (fun z:G=>x*z) (cleanGM.npow_succ k x).symm)))
section Action
variable {A:Type v} [po:PartialOrder A] {t:G} {a:A} [act:MulAction G A]
local instance (priority:=4000) cleanAction : SMul G A := act.toSMul
local instance (priority:=4000) cleanOrder : Preorder A := po.toPreorder
local instance (priority:=4000) cleanALE : LE A := cleanOrder.toLE
variable [cov:CovariantClass G A HSMul.hSMul LE.le]
omit f in
private theorem actLE (x:G) {a b:A} (h:a≤b) : x•a≤x•b :=
  cov.elim x h
theorem smulEqOfLE (h:a≤t•a) : t•a=a := by
  have chain : ∀ k:Nat,a≤(t^k)•a := by
    intro k
    induction k with
    | zero=>rw [cleanGM.npow_zero,act.one_smul]
    | succ k ih=>
      have q:=actLE (t^k) h
      rw [←act.mul_smul,←cleanGM.npow_succ] at q
      exact le_trans ih q
  obtain ⟨n,hn,he⟩:=finitePower t
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have q:=actLE t (chain k)
    rw [←act.mul_smul,←powSuccLeft,he,act.one_smul] at q
    exact le_antisymm q h
theorem smulEqOfGE (h:t•a≤a) : t•a=a := by
  have chain : ∀ k:Nat,(t^k)•a≤a := by
    intro k
    induction k with
    | zero=>rw [cleanGM.npow_zero,act.one_smul]
    | succ k ih=>
      have q:=actLE (t^k) h
      rw [←act.mul_smul,←cleanGM.npow_succ] at q
      exact le_trans q ih
  obtain ⟨n,hn,he⟩:=finitePower t
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have q:=actLE t (chain k)
    rw [←act.mul_smul,←powSuccLeft,he,act.one_smul] at q
    exact le_antisymm h q
end Action

end Group
section AddGroup
variable {G:Type u} [g:AddGroup G] [f:Finite G]
local instance (priority:=4000) cleanGSN : SubNegMonoid G := g.toSubNegMonoid
local instance (priority:=4000) cleanGAM : AddMonoid G := cleanGSN.toAddMonoid
local instance (priority:=4000) cleanGZero : Zero G := cleanGAM.toAddZeroClass.toZero
local instance (priority:=4000) cleanGAdd : Add G := cleanGAM.toAddZeroClass.toAdd
local instance (priority:=4000) cleanGNeg : Neg G := cleanGSN.toNeg
local instance (priority:=4000) cleanGZSMul : SMul Int G := @ZSMul.toSMul G cleanGSN.toZSMul
local instance (priority:=4000) cleanGNSMul : SMul Nat G := @NSMul.toSMul G cleanGAM.toNSMul
local instance (priority:=4000) cleanLCA : AddLeftCancelMonoid G where
  toAddMonoid := cleanGAM
  add_left_cancel a b c h := by
    have q:=congrArg (fun z:G=>-a+z) h
    rw [←add_assoc,g.neg_add_cancel,zero_add,←add_assoc,g.neg_add_cancel,zero_add] at q
    exact q
theorem existsZMultiple (x:G) : ∃ i:Int,∃ (_ : i≠0),i•x=0 := by
  obtain ⟨n,hn,hx⟩:=finiteAddPower x
  refine ⟨Int.ofNat n,?_,?_⟩
  · intro e;exact Nat.ne_of_gt hn (Int.ofNat.inj e)
  · have hz (k:Nat) : (Int.ofNat k)•x=k•x := by
      induction k with
      | zero=>exact (cleanGSN.zsmul_zero' x).trans (cleanGAM.nsmul_zero x).symm
      | succ k ih=>exact (cleanGSN.zsmul_succ' k x).trans ((congrArg (fun z:G=>z+x) ih).trans (cleanGAM.nsmul_succ k x).symm)
    exact (hz n).trans hx
end AddGroup

end Peanlib.CloudFinitePigeonOrder
#print axioms Peanlib.CloudFinitePigeonOrder.finiteOrder
#print axioms Peanlib.CloudFinitePigeonOrder.finiteAddOrder

#print axioms Peanlib.CloudFinitePigeonOrder.existsZPower
#print axioms Peanlib.CloudFinitePigeonOrder.existsZMultiple

#print axioms Peanlib.CloudFinitePigeonOrder.smulEqOfLE
#print axioms Peanlib.CloudFinitePigeonOrder.smulEqOfGE
