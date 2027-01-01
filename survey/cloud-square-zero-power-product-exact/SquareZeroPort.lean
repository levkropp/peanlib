import GroupPowerPort
import Mathlib.Algebra.TrivSqZeroExt.Basic
namespace Peanlib.CloudSquareZero
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
open MulOpposite
universe u v w
variable {R:Type u} {M:Type v}
set_option linter.unusedSectionVars false
local instance (priority:=4000) cleanOpMonoid [Monoid R] : Monoid Rᵐᵒᵖ where
  mul a b := op (unop b * unop a)
  one := op 1
  mul_assoc x y z := congrArg op (mul_assoc (unop z) (unop y) (unop x)).symm
  one_mul x := congrArg op (mul_one x.unop)
  mul_one x := congrArg op (one_mul x.unop)
  npow n a := op (a.unop^n)
  npow_zero x := congrArg op (pow_zero x.unop)
  npow_succ n x := congrArg op (leftSucc x.unop n)
local instance (priority:=4000) cleanOpSemigroup [Monoid R] : Semigroup Rᵐᵒᵖ := (cleanOpMonoid (R:=R)).toSemigroup
private theorem appendAssocCF {A:Type w}(l r t:List A):(l++r)++t=l++(r++t):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a::·) ih
private theorem rangeLoopAppend (n:Nat)(acc:List Nat) : List.range.loop n acc=List.range.loop n []++acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change List.range.loop n (n::acc)=List.range.loop n [n]++acc
    rw [ih (n::acc),ih [n],appendAssocCF];rfl
private theorem rangeSuccCF (n:Nat): List.range (n+1)=List.range n++[n] := rangeLoopAppend n [n]
private theorem memAppendCF {A:Type w} {a:A} {l r:List A} (h:a∈l++r): a∈l ∨ a∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons b l ih =>
    change a ∈ b::(l++r) at h
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h => cases ih h with
      | inl h => exact Or.inl (.tail _ h)
      | inr h => exact Or.inr h
private theorem rangeBoundCF (n:Nat) (i:Nat) (h:i∈List.range n) : i<n := by
  refine propagate (fun n=>∀ i, i∈List.range n→i<n) ?_ ?_ n i h
  · intro i h;cases h
  · intro k ih i h
    rw [rangeSuccCF] at h
    cases memAppendCF h with
    | inl e => exact Nat.lt_trans (ih i e) (Nat.lt_succ_self k)
    | inr e => cases e with
      | head => exact Nat.lt_succ_self k
      | tail _ e => cases e
private theorem lengthAppendCF {A:Type w} (l r:List A) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => rw [List.nil_append,List.length_nil,Nat.zero_add]
  | cons a l ih => rw [List.cons_append,List.length_cons,List.length_cons,ih,Nat.succ_add]
private theorem lengthRangeCF (n:Nat) : (List.range n).length=n := by
  refine propagate (fun n=>(List.range n).length=n) ?_ ?_ n
  · rfl
  · intro k ih;rw [rangeSuccCF,lengthAppendCF,ih];rfl
private theorem succLeft [AddMonoid M] (c:M) (n:Nat):(n+1)•c=c+n•c := by
  refine propagate (fun k=>(k+1)•c=c+k•c) ?_ ?_ n
  · rw [succ_nsmul,zero_nsmul,zero_add,add_zero]
  · intro k ih
    calc
      (k+2)•c=(k+1)•c+c:=succ_nsmul c (k+1)
      _=(c+k•c)+c:=congrArg (fun z:M=>z+c) ih
      _=c+(k•c+c):=add_assoc _ _ _
      _=c+(k+1)•c:=congrArg (fun z:M=>c+z) (succ_nsmul c k).symm
private theorem sumConstCF {A:Type w} [AddMonoid M] (f:A→M) (l:List A) (c:M)
    (h:∀ a, a∈l → f a=c) : (l.map f).sum=l.length•c := by
  induction l with
  | nil => rw [List.map_nil,List.sum_nil,List.length_nil,zero_nsmul]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,h a (.head _),ih (fun x hx=>h x (.tail a hx)),List.length_cons,succLeft]
local instance (priority:=4000) cleanSquarePow [Monoid R] [AddMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M] : Pow (TrivSqZeroExt R M) Nat :=
  ⟨fun x n => ⟨x.fst^n, ((List.range n).map fun i => op (x.fst^i) • (x.fst^(n.pred-i) • x.snd)).sum⟩⟩
section Base
variable [Monoid R] [AddMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M]
private theorem zeroTerms (r:R) (n:Nat) : (((List.range n).map fun i=> (op (r^i)) • (r^(n.pred-i) • (0:M))).sum)=0 := by
  have h:=sumConstCF (fun i:Nat=>(op (r^i)) • (r^(n.pred-i) • (0:M))) (List.range n) 0 (fun i _=>by rw [smul_zero,smul_zero])
  exact h.trans (nsmul_zero _)
theorem inlPow (r:R) (n:Nat) : (TrivSqZeroExt.inl r ^ n : TrivSqZeroExt R M)=TrivSqZeroExt.inl (r^n) := by
  apply Prod.ext
  · rfl
  · change (((List.range n).map fun i=> (op (r^i)) • (r^(n.pred-i) • (0:M))).sum)=0
    exact zeroTerms r n
end Base
section Commute
variable [Monoid R] [AddMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
private theorem commuteScalar (r:R) (m:M) (h:op r • m=r•m) (n:Nat) : op (r^n)•m=r^n•m := by
  refine propagate (fun n=>op (r^n)•m=r^n•m) ?_ ?_ n
  · rw [pow_zero,op_one,one_smul,one_smul]
  · intro k ih
    rw [pow_succ,op_mul,mul_smul,mul_smul,ih,←smul_comm (r^k) (op r) m,h]
private theorem termConst (r:R) (m:M) (h:op r•m=r•m) (n i:Nat) (hi:i≤n):
    op (r^i) • (r^(n-i) • m)=r^n•m := by
  rw [←smul_comm (r^(n-i)) (op (r^i)) m,commuteScalar r m h,←mul_smul,←addPower,(Nat.add_comm (n-i) i).trans (Peanlib.Compare.addSub hi)]
theorem sndComm (x:TrivSqZeroExt R M) (n:Nat) (h:op x.fst•x.snd=x.fst•x.snd):
    TrivSqZeroExt.snd (x^n)=n•(x.fst^n.pred•x.snd) := by
  change (((List.range n).map fun i=> op (x.fst^i) • (x.fst^(n.pred-i) • x.snd)).sum)=_
  cases n with
  | zero => rw [List.range_zero,List.map_nil,List.sum_nil,zero_nsmul]
  | succ k =>
    change (((List.range (k+1)).map fun i=> op (x.fst^i) • (x.fst^(k-i) • x.snd)).sum)=(k+1)•(x.fst^k•x.snd)
    have hh:=sumConstCF (fun i:Nat=>op (x.fst^i) • (x.fst^(k-i) • x.snd)) (List.range (k+1)) (x.fst^k•x.snd) (fun i hi=>termConst x.fst x.snd h k i (Nat.le_of_lt_succ (rangeBoundCF (k+1) i hi)))
    rw [lengthRangeCF] at hh
    exact hh
theorem sndCommRight (x:TrivSqZeroExt R M) (n:Nat) (h:op x.fst•x.snd=x.fst•x.snd):
    TrivSqZeroExt.snd (x^n)=n•(op (x.fst^n.pred)•x.snd) := by
  rw [commuteScalar x.fst x.snd h]
  exact sndComm x n h
end Commute
section Central
variable [CommMonoid R] [AddMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M] [IsCentralScalar R M]
theorem sndCentral (x:TrivSqZeroExt R M) (n:Nat):
    TrivSqZeroExt.snd (x^n)=n•(x.fst^n.pred•x.snd) := sndComm x n (op_smul_eq_smul _ _)
end Central
section Products
variable [Monoid R] [AddMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
theorem fstProd (l:List (TrivSqZeroExt R M)) : l.prod.fst=(l.map TrivSqZeroExt.fst).prod := by
  have h:=propagate (fun n=>∀ l:List (TrivSqZeroExt R M),l.length≤n→l.prod.fst=(l.map TrivSqZeroExt.fst).prod) ?_ ?_ l.length
  · exact h l (Nat.le_refl _)
  · intro l hl
    cases l with
    | nil=>rfl
    | cons a l=>exact False.elim (Nat.not_succ_le_zero _ hl)
  · intro k ih l hl
    cases l with
    | nil=>rfl
    | cons a l=>
      rw [List.prod_cons,List.map_cons,List.prod_cons]
      change a.fst*l.prod.fst=a.fst*(l.map TrivSqZeroExt.fst).prod
      exact congrArg (a.fst*·) (ih l (Nat.le_of_succ_le_succ hl))
end Products
section ProductSum
variable [Monoid R] [AddCommMonoid M] [DistribMulAction R M] [DistribMulAction Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
private theorem zipShiftCF {A:Type w} (l:List A) (i:Nat) :
    l.zipIdx (i+1)=(l.zipIdx i).map (fun p=>(p.1,p.2+1)) := by
  induction l generalizing i with
  | nil=>rfl
  | cons a l ih=>
    change (a,i+1)::l.zipIdx ((i+1)+1) = (a,i+1)::(l.zipIdx (i+1)).map (fun p=>(p.1,p.2+1))
    exact congrArg ((a,i+1)::·) (ih (i+1))
private theorem mapMapCF {A:Type u}{B:Type v}{C:Type w} (f:A→B)(g:B→C)(l:List A):
    (l.map f).map g=l.map (fun a=>g (f a)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (g (f a)::·) ih
private theorem sumScaleCF {A:Type w}(f:A→M)(l:List A)(r:R):
    (l.map (fun a=>r•f a)).sum=r•(l.map f).sum := by
  induction l with
  | nil=>rw [List.map_nil,List.sum_nil,List.map_nil,List.sum_nil,smul_zero]
  | cons a l ih=>rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,smul_add]
private def termProd (l:List (TrivSqZeroExt R M)) (p:TrivSqZeroExt R M×Nat) : M :=
  op ((l.map TrivSqZeroExt.fst).drop p.2.succ).prod • ((l.map TrivSqZeroExt.fst).take p.2).prod • p.1.snd
private theorem termHead (x:TrivSqZeroExt R M) (l:List (TrivSqZeroExt R M)):
    termProd (x::l) (x,0)=op (l.map TrivSqZeroExt.fst).prod•x.snd := by
  change op (l.map TrivSqZeroExt.fst).prod • ((1:R)•x.snd) = _
  rw [one_smul]
private theorem termTail (x:TrivSqZeroExt R M) (l:List (TrivSqZeroExt R M)) (p:TrivSqZeroExt R M×Nat):
    termProd (x::l) (p.1,p.2+1)=x.fst•termProd l p := by
  change op ((l.map TrivSqZeroExt.fst).drop p.2.succ).prod • ((x.fst*((l.map TrivSqZeroExt.fst).take p.2).prod)•p.1.snd)=
    x.fst•(op ((l.map TrivSqZeroExt.fst).drop p.2.succ).prod • ((l.map TrivSqZeroExt.fst).take p.2).prod • p.1.snd)
  rw [mul_smul,←smul_comm]
private theorem mapCongrCF {A:Type w}(l:List A)(f g:A→M)(h:∀ a,f a=g a):l.map f=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (h a) ih
theorem sndProd (l:List (TrivSqZeroExt R M)) :
    l.prod.snd=(l.zipIdx.map (termProd l)).sum := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have hh:(x::l).zipIdx=(x,0)::l.zipIdx.map (fun p=>(p.1,p.2+1)) := congrArg ((x,0)::·) (zipShiftCF l 0)
    rw [hh,List.map_cons,List.sum_cons,termHead,mapMapCF]
    have he:=mapCongrCF l.zipIdx (fun p=>termProd (x::l) (p.1,p.2+1)) (fun p=>x.fst•termProd l p) (termTail x l)
    rw [he,sumScaleCF,←ih,List.prod_cons]
    change x.fst•l.prod.snd+op l.prod.fst•x.snd=op (l.map TrivSqZeroExt.fst).prod•x.snd+x.fst•l.prod.snd
    rw [fstProd,add_comm]
end ProductSum
end Peanlib.CloudSquareZero
