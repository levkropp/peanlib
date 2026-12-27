import ReflectionSupport
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListAntiFold
universe u v w
set_option maxHeartbeats 0

abbrev C := Replay.exportedNegative

theorem foldSnocCF {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))(l:List A)(a:A):(l++[a]).foldr op e=op (l.foldr op e) a := by
  induction l with
  | nil=>exact (rh a).trans (lh a).symm
  | cons x l ih=>exact (congrArg (op x) ih).trans (assoc _ _ _).symm

theorem mapAppendCF {A:Type u}{B:Type v}(g:A→B)(l r:List A):(l++r).map g=l.map g++r.map g := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (g a::·) ih

theorem revAppendCF {A:Type u}(l r:List A):(l++r).reverse=r.reverse++l.reverse := by
  induction l with
  | nil=>exact (rotAppendNil r.reverse).symm
  | cons a l ih=>
    change (a::(l++r)).reverse=r.reverse++(a::l).reverse
    rw [rotReverseCons,rotReverseCons,ih]
    exact rotAppendAssoc _ _ _

theorem revMapCF {A:Type u}{B:Type v}(g:A→B)(l:List A):(l.map g).reverse=l.reverse.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (g a::l.map g).reverse=(a::l).reverse.map g
    rw [rotReverseCons,rotReverseCons,mapAppendCF,ih]
    rfl

theorem revRevCF {A:Type u}(l:List A):l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [rotReverseCons,revAppendCF,ih];rfl

theorem antiFoldOfFnPA {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g y) (g x))(n:Nat)(f:Fin n→A) :
    g ((List.ofFn f).foldr op e)=((List.ofFn f).map g).reverse.foldr opB eB := by
  induction n with
  | zero=>exact ge
  | succ n ih=>
    rw [ofFnSnocPA C n f,mapAppendCF,revAppendCF,foldSnocCF op e lh rh assoc,gh,ih (fun i:Fin n=>f i.castSucc)]
    rfl

theorem antiFoldPA {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g y) (g x))(l:List A) :
    g (l.foldr op e)=(l.map g).reverse.foldr opB eB :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ antiFoldOfFnPA op opB e eB g lh rh assoc ge gh l.length l.get

theorem mapFoldOfFnPA {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g x) (g y))(n:Nat)(f:Fin n→A) :
    g ((List.ofFn f).foldr op e)=((List.ofFn f).map g).foldr opB eB := by
  induction n with
  | zero=>exact ge
  | succ n ih=>
    rw [ofFnSnocPA C n f,mapAppendCF,foldSnocCF op e lh rh assoc]
    change g (op ((List.ofFn (fun i:Fin n=>f i.castSucc)).foldr op e) (f (Fin.last n))) = (((List.ofFn (fun i:Fin n=>f i.castSucc)).map g)++[g (f (Fin.last n))]).foldr opB eB
    rw [foldSnocCF opB eB lhB rhB assocB,gh,ih (fun i:Fin n=>f i.castSucc)]

theorem mapFoldPA {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g x) (g y))(l:List A) :
    g (l.foldr op e)=(l.map g).foldr opB eB :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ mapFoldOfFnPA op opB e eB g lh rh assoc lhB rhB assocB ge gh l.length l.get

abbrev groupDivCF {G:Type u}[Group G]:DivInvMonoid G:=(inferInstance:Group G).toDivInvMonoid
section MulGroup
variable {G:Type u}[Group G]
local instance (priority:=10000) cleanInv : Inv G := (groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne : One G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul : Mul G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul

theorem invOneCF : (1:G)⁻¹=1 := (mul_one (1:G)⁻¹).symm.trans (Group.inv_mul_cancel 1)
theorem mulInvCF (a:G):a*a⁻¹=1 := (congrArg (·*a⁻¹) (inv_inv a)).symm.trans (Group.inv_mul_cancel (a⁻¹))
theorem mulInvRevCF (a b:G):(a*b)⁻¹=b⁻¹*a⁻¹ := by
  have e:(a*b)*(b⁻¹*a⁻¹)=1 := by
    calc
      _=a*(b*(b⁻¹*a⁻¹)) := mul_assoc _ _ _
      _=a*((b*b⁻¹)*a⁻¹) := congrArg (a*·) (mul_assoc _ _ _).symm
      _=a*a⁻¹ := congrArg (a*·) ((congrArg (·*a⁻¹) (mulInvCF b)).trans (one_mul _))
      _=1 := mulInvCF a
  exact left_inv_eq_right_inv (Group.inv_mul_cancel (a*b)) e

theorem exact_prod_inv_reverse (l:List G):l.prod⁻¹=(l.map (fun x=>x⁻¹)).reverse.prod :=
  antiFoldPA (·*·) (·*·) 1 1 (fun x=>x⁻¹) one_mul mul_one mul_assoc invOneCF mulInvRevCF l

theorem exact_prod_reverse_noncomm (l:List G):l.reverse.prod=(l.map (fun x=>x⁻¹)).prod⁻¹ := by
  have h:=exact_prod_inv_reverse l.reverse
  -- Direct map/reverse equation for the mapped reverse list.
  have er:(l.reverse.map (fun x=>x⁻¹)).reverse=l.map (fun x=>x⁻¹) := (congrArg List.reverse (revMapCF (fun x=>x⁻¹) l).symm).trans (revRevCF _)
  rw [er] at h
  exact (inv_inv _).symm.trans (congrArg (fun x:G=>x⁻¹) h)
end MulGroup

abbrev groupSubCF {G:Type u}[AddGroup G]:SubNegMonoid G:=(inferInstance:AddGroup G).toSubNegMonoid
section AddGroup
variable {G:Type u}[AddGroup G]
local instance (priority:=10000) cleanNeg : Neg G := (groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero : Zero G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd : Add G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd

theorem negZeroCF : -(0:G)=0 := (add_zero (-(0:G))).symm.trans (AddGroup.neg_add_cancel 0)
theorem addNegCF (a:G):a+(-a)=0 := (congrArg (·+(-a)) (neg_neg a)).symm.trans (AddGroup.neg_add_cancel (-a))
theorem negAddRevCF (a b:G):-(a+b)=(-b)+(-a) := by
  have e:(a+b)+((-b)+(-a))=0 := by
    calc
      _=a+(b+((-b)+(-a))) := add_assoc _ _ _
      _=a+((b+(-b))+(-a)) := congrArg (a+·) (add_assoc _ _ _).symm
      _=a+(-a) := congrArg (a+·) ((congrArg (·+(-a)) (addNegCF b)).trans (zero_add _))
      _=0 := addNegCF a
  exact left_neg_eq_right_neg (AddGroup.neg_add_cancel (a+b)) e

theorem exact_sum_neg_reverse (l:List G): -l.sum=(l.map (fun x=>-x)).reverse.sum :=
  antiFoldPA (·+·) (·+·) 0 0 (fun x=>-x) zero_add add_zero add_assoc negZeroCF negAddRevCF l

theorem exact_sum_reverse_noncomm (l:List G):l.reverse.sum= -((l.map (fun x=>-x)).sum) := by
  have h:=exact_sum_neg_reverse l.reverse
  have er:(l.reverse.map (fun x=>-x)).reverse=l.map (fun x=>-x) := (congrArg List.reverse (revMapCF (fun x=>-x) l).symm).trans (revRevCF _)
  rw [er] at h
  exact (neg_neg _).symm.trans (congrArg (fun x:G=>-x) h)
end AddGroup

section CommDivision
variable {K:Type u}[DivisionCommMonoid K]
abbrev divisionInvCF : DivInvMonoid K := (inferInstance:DivisionCommMonoid K).toDivisionMonoid.toDivInvMonoid
local instance (priority:=10000) cleanInvD : Inv K := (divisionInvCF (K:=K)).toInv
local instance (priority:=10000) cleanOneD : One K := (divisionInvCF (K:=K)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMulD : Mul K := (divisionInvCF (K:=K)).toMonoid.toMulOneClass.toMul

theorem exact_prod_inv (l:List K):l.prod⁻¹=(l.map (fun x=>x⁻¹)).prod :=
  mapFoldPA (·*·) (·*·) 1 1 (fun x=>x⁻¹) one_mul mul_one mul_assoc one_mul mul_one mul_assoc
    (DivisionMonoid.inv_eq_of_mul 1 1 (mul_one 1)) (fun a b=>(DivisionMonoid.mul_inv_rev a b).trans (mul_comm _ _)) l
end CommDivision

section CommSubtraction
variable {K:Type u}[SubtractionCommMonoid K]
abbrev subtractionNegCF : SubNegMonoid K := (inferInstance:SubtractionCommMonoid K).toSubtractionMonoid.toSubNegMonoid
local instance (priority:=10000) cleanNegD : Neg K := (subtractionNegCF (K:=K)).toNeg
local instance (priority:=10000) cleanZeroD : Zero K := (subtractionNegCF (K:=K)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAddD : Add K := (subtractionNegCF (K:=K)).toAddMonoid.toAddZeroClass.toAdd

theorem exact_sum_neg (l:List K): -l.sum=(l.map (fun x=>-x)).sum :=
  mapFoldPA (·+·) (·+·) 0 0 (fun x=>-x) zero_add add_zero add_assoc zero_add add_zero add_assoc
    (SubtractionMonoid.neg_eq_of_add 0 0 (add_zero 0)) (fun a b=>(SubtractionMonoid.neg_add_rev a b).trans (add_comm _ _)) l
end CommSubtraction
end Peanlib.ListAntiFold
#print axioms Peanlib.ListAntiFold.exact_prod_inv_reverse
#print axioms Peanlib.ListAntiFold.exact_prod_reverse_noncomm
#print axioms Peanlib.ListAntiFold.exact_sum_neg_reverse
#print axioms Peanlib.ListAntiFold.exact_sum_reverse_noncomm
#print axioms Peanlib.ListAntiFold.exact_prod_inv
#print axioms Peanlib.ListAntiFold.exact_sum_neg
