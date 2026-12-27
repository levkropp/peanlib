import ListNeutralFold
import ListGroupFold
open Peanlib.ListNeutralFold Peanlib.ListFilterFold Peanlib.CastListFold Peanlib.ListZipFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinNatRangeFold
namespace Peanlib.ListSingleCountFold
universe u v
set_option maxHeartbeats 0

theorem countGoAppendCF {A:Type u}(p:A→Bool)(l r:List A)(k:Nat):List.countP.go p (l++r) k=List.countP.go p r (List.countP.go p l k) := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then List.countP.go p (l++r) (k+1) else List.countP.go p (l++r) k)=List.countP.go p r (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)
    cases p a with | false=>exact ih k | true=>exact ih (k+1)

theorem countSnocCF {A:Type u}[BEq A](a x:A)(l:List A):(l++[x]).count a=match x==a with | true=>l.count a+1 | false=>l.count a := by
  unfold List.count List.countP
  rw [countGoAppendCF]
  change (bif x==a then List.countP.go (fun x=>x==a) l 0+1 else List.countP.go (fun x=>x==a) l 0)=_ 
  cases x==a <;> rfl

theorem beqTrueCF {A:Type u}[BEq A][LawfulBEq A]{a b:A}(h:a=b):(a==b)=true := h ▸ beq_self_eq_true _

theorem beqFalseCF {A:Type u}[BEq A][LawfulBEq A]{a b:A}(h:a≠b):(a==b)=false := by
  cases hb:(a==b) with | false=>rfl | true=>exact False.elim (h (LawfulBEq.eq_of_beq hb))

theorem mapIdCF {A:Type u}(l:List A):l.map id=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

section Mul
variable {A:Type u}{M:Type v}[Monoid M][DecidableEq A]
theorem finiteSinglePowPA (a:A)(f:A→M)(n:Nat)(v:Fin n→A)(h:∀ i,v i≠a→f (v i)=1): ((List.ofFn v).map f).prod=(f a)^((List.ofFn v).count a) := by
  induction n with
  | zero=>exact (pow_zero _).symm
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>v i.castSucc);let x:=v (Fin.last n)
    rw [ofFnSnocPA C n v,mapAppendCF, countSnocCF]
    change ((l.map f)++[f x]).prod=(f a)^(match x==a with | true=>l.count a+1 | false=>l.count a)
    have e:((l.map f)++[f x]).prod=(l.map f).prod*f x:=foldSnoc (·*·) 1 one_mul mul_one mul_assoc _ _
    rw [e,ih (fun i:Fin n=>v i.castSucc) (fun i=>h i.castSucc)]
    by_cases hx:x=a
    · rw [beqTrueCF hx,hx];exact (pow_succ _ _).symm
    · rw [beqFalseCF hx,h (Fin.last n) hx];exact mul_one _

theorem exact_prod_map_eq_pow_single {l:List A}(a:A)(f:A→M)(hf:∀ a',a'≠a→a'∈l→f a'=1): (l.map f).prod=(f a)^(l.count a) :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ finiteSinglePowPA a f l.length l.get (fun i hi=>hf _ hi (basicGetMemPA (unshiftC C) l i))

theorem exact_prod_eq_pow_single {M:Type u}[Monoid M]{l:List M}[DecidableEq M](a:M)(h:∀ a',a'≠a→a'∈l→a'=1):l.prod=a^(l.count a) :=
  (congrArg List.prod (mapIdCF l).symm).trans (exact_prod_map_eq_pow_single a id h)
end Mul

section Add
variable {A:Type u}{M:Type v}[AddMonoid M][DecidableEq A]
theorem finiteSingleNSMulPA (a:A)(f:A→M)(n:Nat)(v:Fin n→A)(h:∀ i,v i≠a→f (v i)=0): ((List.ofFn v).map f).sum=((List.ofFn v).count a) • (f a) := by
  induction n with
  | zero=>exact (zero_nsmul _).symm
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>v i.castSucc);let x:=v (Fin.last n)
    rw [ofFnSnocPA C n v,mapAppendCF, countSnocCF]
    change ((l.map f)++[f x]).sum=(match x==a with | true=>l.count a+1 | false=>l.count a) • (f a)
    have e:((l.map f)++[f x]).sum=(l.map f).sum+f x:=foldSnoc (·+·) 0 zero_add add_zero add_assoc _ _
    rw [e,ih (fun i:Fin n=>v i.castSucc) (fun i=>h i.castSucc)]
    by_cases hx:x=a
    · rw [beqTrueCF hx,hx];exact (succ_nsmul _ _).symm
    · rw [beqFalseCF hx,h (Fin.last n) hx];exact add_zero _

theorem exact_sum_map_eq_nsmul_single {l:List A}(a:A)(f:A→M)(hf:∀ a',a'≠a→a'∈l→f a'=0): (l.map f).sum=(l.count a) • (f a) :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ finiteSingleNSMulPA a f l.length l.get (fun i hi=>hf _ hi (basicGetMemPA (unshiftC C) l i))

theorem exact_sum_eq_nsmul_single {M:Type u}[AddMonoid M]{l:List M}[DecidableEq M](a:M)(h:∀ a',a'≠a→a'∈l→a'=0):l.sum=(l.count a) • a :=
  (congrArg List.sum (mapIdCF l).symm).trans (exact_sum_map_eq_nsmul_single a id h)
end Add

section GroupMul
variable {G:Type u}[CommGroup G]{A:Type v}[DecidableEq A]
local instance (priority:=10000) cleanDiv : Div G := (Peanlib.ListGroupFold.groupDivCF (G:=G)).toDiv
local instance (priority:=10000) cleanInv : Inv G := (Peanlib.ListGroupFold.groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne : One G := (Peanlib.ListGroupFold.groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul : Mul G := (Peanlib.ListGroupFold.groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul

theorem divTimesCF (x y:G):(x/y)*y=x := by
  rw [Peanlib.ListGroupFold.divEqCF,mul_assoc,Group.inv_mul_cancel,mul_one]

theorem finiteIteRatioPA (f g:A→G)(a:A)(n:Nat)(v:Fin n→A): ((List.ofFn v).map (fun x=>if x=a then f x else g x)).prod=(f a/g a)^((List.ofFn v).count a)*((List.ofFn v).map g).prod := by
  induction n with
  | zero=>exact ((congrArg (·*1) (pow_zero (f a/g a))).trans (mul_one _)).symm
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>v i.castSucc);let x:=v (Fin.last n)
    rw [ofFnSnocPA C n v,mapAppendCF,mapAppendCF,countSnocCF]
    change ((l.map (fun x=>if x=a then f x else g x))++[if x=a then f x else g x]).prod=(f a/g a)^(match x==a with | true=>l.count a+1 | false=>l.count a)*((l.map g)++[g x]).prod
    have e:((l.map (fun x=>if x=a then f x else g x))++[if x=a then f x else g x]).prod=(l.map (fun x=>if x=a then f x else g x)).prod*(if x=a then f x else g x):=foldSnoc (·*·) 1 one_mul mul_one mul_assoc _ _
    have e2:((l.map g)++[g x]).prod=(l.map g).prod*g x:=foldSnoc (·*·) 1 one_mul mul_one mul_assoc _ _
    rw [e,e2,ih (fun i:Fin n=>v i.castSucc)]
    by_cases hx:x=a
    · rw [if_pos hx,beqTrueCF hx,hx,pow_succ]
      exact ((swapMiddleCF (·*·) mul_assoc mul_comm ((f a/g a)^l.count a) (f a/g a) (l.map g).prod (g a)).trans (congrArg (fun z=>((f a/g a)^l.count a*(l.map g).prod)*z) (divTimesCF (f a) (g a)))).symm
    · rw [if_neg hx,beqFalseCF hx];exact mul_assoc _ _ _

theorem exact_prod_map_ite_eq (l:List A)(f g:A→G)(a:A): (l.map (fun x=>if x=a then f x else g x)).prod=(f a/g a)^(l.count a)*(l.map g).prod :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ finiteIteRatioPA f g a l.length l.get
end GroupMul

section GroupAdd
variable {G:Type u}[AddCommGroup G]{A:Type v}[DecidableEq A]
local instance (priority:=10000) cleanSub : Sub G := (Peanlib.ListGroupFold.groupSubCF (G:=G)).toSub
local instance (priority:=10000) cleanNeg : Neg G := (Peanlib.ListGroupFold.groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero : Zero G := (Peanlib.ListGroupFold.groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd : Add G := (Peanlib.ListGroupFold.groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd

theorem subPlusCF (x y:G):(x-y)+y=x := by
  rw [Peanlib.ListGroupFold.subEqCF,add_assoc,AddGroup.neg_add_cancel,add_zero]

theorem finiteIteDiffPA (f g:A→G)(a:A)(n:Nat)(v:Fin n→A): ((List.ofFn v).map (fun x=>if x=a then f x else g x)).sum=((List.ofFn v).count a)•(f a-g a)+((List.ofFn v).map g).sum := by
  induction n with
  | zero=>exact ((congrArg (·+0) (zero_nsmul (f a-g a))).trans (add_zero _)).symm
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>v i.castSucc);let x:=v (Fin.last n)
    rw [ofFnSnocPA C n v,mapAppendCF,mapAppendCF,countSnocCF]
    change ((l.map (fun x=>if x=a then f x else g x))++[if x=a then f x else g x]).sum=(match x==a with | true=>l.count a+1 | false=>l.count a)•(f a-g a)+((l.map g)++[g x]).sum
    have e:((l.map (fun x=>if x=a then f x else g x))++[if x=a then f x else g x]).sum=(l.map (fun x=>if x=a then f x else g x)).sum+(if x=a then f x else g x):=foldSnoc (·+·) 0 zero_add add_zero add_assoc _ _
    have e2:((l.map g)++[g x]).sum=(l.map g).sum+g x:=foldSnoc (·+·) 0 zero_add add_zero add_assoc _ _
    rw [e,e2,ih (fun i:Fin n=>v i.castSucc)]
    by_cases hx:x=a
    · rw [if_pos hx,beqTrueCF hx,hx,succ_nsmul]
      exact ((swapMiddleCF (·+·) add_assoc add_comm (l.count a•(f a-g a)) (f a-g a) (l.map g).sum (g a)).trans (congrArg (fun z=>(l.count a•(f a-g a)+(l.map g).sum)+z) (subPlusCF (f a) (g a)))).symm
    · rw [if_neg hx,beqFalseCF hx];exact add_assoc _ _ _

theorem exact_sum_map_ite_eq (l:List A)(f g:A→G)(a:A): (l.map (fun x=>if x=a then f x else g x)).sum=(l.count a)•(f a-g a)+(l.map g).sum :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ finiteIteDiffPA f g a l.length l.get
end GroupAdd
end Peanlib.ListSingleCountFold
#print axioms Peanlib.ListSingleCountFold.exact_prod_map_eq_pow_single
#print axioms Peanlib.ListSingleCountFold.exact_prod_eq_pow_single
#print axioms Peanlib.ListSingleCountFold.exact_sum_map_eq_nsmul_single
#print axioms Peanlib.ListSingleCountFold.exact_sum_eq_nsmul_single
#print axioms Peanlib.ListSingleCountFold.exact_prod_map_ite_eq
#print axioms Peanlib.ListSingleCountFold.exact_sum_map_ite_eq
