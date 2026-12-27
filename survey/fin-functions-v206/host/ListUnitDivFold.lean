import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListUnitDivFold
universe u v
set_option maxHeartbeats 0

-- Dependent finite block concatenation, using the actual PA snoc index representation.
theorem sigmaAppendCF {A:Type u}{S:A→Type v}(l r:List A)(f:∀ a,List (S a)) : (l++r).sigma f=l.sigma f++r.sigma f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a).map (Sigma.mk a)++(l++r).sigma f=((f a).map (Sigma.mk a)++l.sigma f)++r.sigma f
    exact (congrArg ((f a).map (Sigma.mk a)++·) ih).trans (rotAppendAssoc _ _ _).symm

theorem sigmaLenOfFnPA {A:Type u}{S:A→Type v}(n:Nat)(f:Fin n→A)(g:∀ a,List (S a)) : ((List.ofFn f).sigma g).length=((List.ofFn f).map (fun a=>(g a).length)).foldr Nat.add 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>f i.castSucc);let a:=f (Fin.last n)
    rw [ofFnSnocPA C n f,sigmaAppendCF,mapAppendCF]
    change (l.sigma g++((g a).map (Sigma.mk a)++[])).length=((l.map (fun a=>(g a).length))++[(g a).length]).foldr Nat.add 0
    rw [rotAppendNil,rotAppendLen,basicMapLengthCF,foldSnocCF Nat.add 0 Nat.zero_add Nat.add_zero Nat.add_assoc]
    exact congrArg (·+(g a).length) (ih (fun i:Fin n=>f i.castSucc))

theorem exact_length_sigma {A:Type u}{S:A→Type v}(l:List A)(f:∀ a,List (S a)) : (l.sigma f).length=(l.map (fun a=>(f a).length)).foldr Nat.add 0 :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ sigmaLenOfFnPA l.length l.get f

-- Finite membership and strictly increasing embedding are witnessed using
-- the same independently checked PA selector certificate.
theorem eraseFactorPA {M:Type u}[CommMonoid M](l:List M)(i:Nat)(h:i<l.length):l.prod=(l.get ⟨i,h⟩)*(l.eraseIdx i).prod := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi:= (nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr h))
      let b:=l.get ⟨i,hi⟩
      change a*l.prod=b*(a*(l.eraseIdx i).prod)
      exact (congrArg (a*·) (ih i hi)).trans ((mul_assoc _ _ _).symm.trans ((congrArg (·*(l.eraseIdx i).prod) (mul_comm a b)).trans (mul_assoc _ _ _)))

theorem exact_dvd_prod {M:Type u}[CommMonoid M]{a:M}{l:List M}(h:a∈l):∃ c:M,l.prod=a*c := by
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) h
  exact ⟨(l.eraseIdx i.val).prod,(eraseFactorPA l i.val i.isLt).trans (congrArg (·*(l.eraseIdx i.val).prod) e)⟩

theorem embDvdFoldPA {M:Type u}[CommMonoid M](l r:List M)(h:basicEmbeddingCF l r):∃ c:M,r.prod=l.prod*c := by
  induction r generalizing l with
  | nil=>
    cases l with
    | nil=>exact ⟨1,(one_mul 1).symm⟩
    | cons a l=>obtain ⟨f,_,_⟩:=h;exact False.elim (Nat.not_lt_zero _ (f (basicZeroFinPA (zeroC C) l.length)).isLt)
  | cons b r ih=>
    cases l with
    | nil=>exact ⟨(b::r).prod,(one_mul _).symm⟩
    | cons a l=>
      cases basicEmbedTailDecompPA (shiftC C) (unshiftC C) (zeroC C) a b l r h with
      | inl hh=>
        obtain ⟨c,ec⟩:=ih (a::l) hh
        refine ⟨b*c,?_⟩
        change b*r.prod=(a::l).prod*(b*c)
        exact (congrArg (b*·) ec).trans ((mul_assoc _ _ _).symm.trans ((congrArg (·*c) (mul_comm b (a::l).prod)).trans (mul_assoc _ _ _)))
      | inr hh=>
        obtain ⟨e,he⟩:=hh
        obtain ⟨c,ec⟩:=ih l he
        refine ⟨c,?_⟩
        change b*r.prod=(a*l.prod)*c
        exact (congrArg (b*·) ec).trans ((congrArg (·*(l.prod*c)) e.symm).trans (mul_assoc _ _ _).symm)

theorem exact_Sublist_prod_dvd_prod {M:Type u}[CommMonoid M]{l r:List M}(h:l.Sublist r):∃ c:M,r.prod=l.prod*c :=
  embDvdFoldPA l r (basicSubToEmbedPA (shiftC C) (unshiftC C) (zeroC C) h)

-- Generic indexed finite-fold closure and pointwise reconstruction.
theorem finiteClosedPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (P:A→Prop)(he:P e)(comp:∀ a b,P a→P b→P (op a b))(n:Nat)(f:Fin n→A)(h:∀ i,P (f i)):P ((List.ofFn f).foldr op e) := by
  induction n with
  | zero=>exact he
  | succ n ih=>
    rw [ofFnSnocPA C n f,foldSnocCF op e lh rh assoc]
    exact comp _ _ (ih (fun i:Fin n=>f i.castSucc) (fun i=>h i.castSucc)) (h (Fin.last n))

theorem finiteClosedBackPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (P:A→Prop)(decomp:∀ a b,P (op a b)→P a∧P b)(n:Nat)(f:Fin n→A)(h:P ((List.ofFn f).foldr op e)):∀ i,P (f i) := by
  induction n with
  | zero=>intro i;exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih=>
    rw [ofFnSnocPA C n f,foldSnocCF op e lh rh assoc] at h
    have hp:=decomp _ _ h
    intro i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hi=>exact ih (fun j:Fin n=>f j.castSucc) hp.1 ⟨i.val,hi⟩
    | inr hi=>exact (Fin.eq_of_val_eq hi : i=Fin.last n).symm ▸ hp.2

theorem listClosedPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (P:A→Prop)(he:P e)(comp:∀ a b,P a→P b→P (op a b))(l:List A)(h:∀ a∈l,P a):P (l.foldr op e) :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ finiteClosedPA op e lh rh assoc P he comp l.length l.get (fun i=>h _ (basicGetMemPA (unshiftC C) l i))

theorem listClosedBackPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (P:A→Prop)(decomp:∀ a b,P (op a b)→P a∧P b)(l:List A)(h:P (l.foldr op e)):∀ a∈l,P a := by
  have h' : P ((List.ofFn l.get).foldr op e) := (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l).symm ▸ h
  intro a ha
  obtain ⟨i,ei⟩:=basicMemGetPA (shiftC C) (zeroC C) ha
  exact ei ▸ finiteClosedBackPA op e lh rh assoc P decomp l.length l.get h' i

section MulUnit
variable {M:Type u}[Monoid M]
theorem unitOneCF : IsUnit (1:M) := ⟨⟨1,1,mul_one _,mul_one _⟩,rfl⟩
theorem unitMulCF (a b:M)(ha:IsUnit a)(hb:IsUnit b):IsUnit (a*b) := IsUnit.mul ha hb

theorem exact_prod_isUnit {L:List M}(h:∀ a∈L,IsUnit a):IsUnit L.prod :=
  listClosedPA (·*·) 1 one_mul mul_one mul_assoc IsUnit unitOneCF unitMulCF L h
end MulUnit
section CommMulUnit
variable {M:Type u}[CommMonoid M]
theorem unitSplitCF (a b:M)(h:IsUnit (a*b)):IsUnit a∧IsUnit b := by
  obtain ⟨u,hu⟩:=h
  have he:(a*b)*u.inv=1:=hu ▸ u.val_inv
  have ha:a*(b*u.inv)=1:=(mul_assoc _ _ _).symm.trans he
  have hb:b*(a*u.inv)=1:=(mul_assoc _ _ _).symm.trans ((congrArg (·*u.inv) (mul_comm b a)).trans he)
  exact ⟨⟨⟨a,b*u.inv,ha,(mul_comm _ _).trans ha⟩,rfl⟩,⟨⟨b,a*u.inv,hb,(mul_comm _ _).trans hb⟩,rfl⟩⟩

theorem exact_prod_isUnit_iff {L:List M}:IsUnit L.prod↔∀ a∈L,IsUnit a :=
  ⟨listClosedBackPA (·*·) 1 one_mul mul_one mul_assoc IsUnit unitSplitCF L,exact_prod_isUnit⟩
end CommMulUnit
section AddUnit
variable {M:Type u}[AddMonoid M]
theorem unitZeroCF : IsAddUnit (0:M) := ⟨⟨0,0,add_zero _,add_zero _⟩,rfl⟩
theorem unitAddCF (a b:M)(ha:IsAddUnit a)(hb:IsAddUnit b):IsAddUnit (a+b) := IsAddUnit.add ha hb

theorem exact_sum_isAddUnit {L:List M}(h:∀ a∈L,IsAddUnit a):IsAddUnit L.sum :=
  listClosedPA (·+·) 0 zero_add add_zero add_assoc IsAddUnit unitZeroCF unitAddCF L h
end AddUnit
section CommAddUnit
variable {M:Type u}[AddCommMonoid M]
theorem addUnitSplitCF (a b:M)(h:IsAddUnit (a+b)):IsAddUnit a∧IsAddUnit b := by
  obtain ⟨u,hu⟩:=h
  have he:(a+b)+u.neg=0:=hu ▸ u.val_neg
  have ha:a+(b+u.neg)=0:=(add_assoc _ _ _).symm.trans he
  have hb:b+(a+u.neg)=0:=(add_assoc _ _ _).symm.trans ((congrArg (·+u.neg) (add_comm b a)).trans he)
  exact ⟨⟨⟨a,b+u.neg,ha,(add_comm _ _).trans ha⟩,rfl⟩,⟨⟨b,a+u.neg,hb,(add_comm _ _).trans hb⟩,rfl⟩⟩

theorem exact_sum_isAddUnit_iff {L:List M}:IsAddUnit L.sum↔∀ a∈L,IsAddUnit a :=
  ⟨listClosedBackPA (·+·) 0 zero_add add_zero add_assoc IsAddUnit addUnitSplitCF L,exact_sum_isAddUnit⟩
end CommAddUnit
end Peanlib.ListUnitDivFold
#print axioms Peanlib.ListUnitDivFold.exact_length_sigma
#print axioms Peanlib.ListUnitDivFold.exact_dvd_prod
#print axioms Peanlib.ListUnitDivFold.exact_Sublist_prod_dvd_prod
#print axioms Peanlib.ListUnitDivFold.exact_prod_isUnit
#print axioms Peanlib.ListUnitDivFold.exact_prod_isUnit_iff
#print axioms Peanlib.ListUnitDivFold.exact_sum_isAddUnit
#print axioms Peanlib.ListUnitDivFold.exact_sum_isAddUnit_iff
