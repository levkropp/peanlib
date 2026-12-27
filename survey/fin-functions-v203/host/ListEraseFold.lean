import ListSingleCountFold
open Peanlib.ListSingleCountFold Peanlib.ListIndexFold Peanlib.ListNeutralFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListEraseFold
universe u v
set_option maxHeartbeats 0

theorem firstHitPA {A:Type u}[DecidableEq A](a:A)(l:List A)(h:a∈l) : ∃ i:Nat,∃ hi:i<l.length,l.get ⟨i,hi⟩=a ∧ ∀ j (hj:j<i) (hj':j<l.length),l.get ⟨j,hj'⟩≠a := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons x l ih=>
    by_cases e:x=a
    · exact ⟨0,(nLtIff _ _).mp (zeroC C l.length),e,fun j hj _=>False.elim (Nat.not_lt_zero _ hj)⟩
    · have ht:a∈l:=by cases h with | head=>exact False.elim (e rfl) | tail _ h=>exact h
      obtain ⟨i,hi,he,hfirst⟩:=ih ht
      have hs:i+1<(x::l).length:=(nLtIff _ _).mp (shiftC C l.length i ((nLtIff _ _).mpr hi))
      refine ⟨i+1,hs,he,?_⟩
      intro j hj hj'
      cases j with
      | zero=>exact e
      | succ j=>exact hfirst j (unshiftIndexCF i j hj) (unshiftIndexCF l.length j hj')

theorem eraseFirstPA {A:Type u}[DecidableEq A](a:A)(l:List A)(i:Nat)(hi:i<l.length)(he:l.get ⟨i,hi⟩=a)(hfirst:∀ j (hj:j<i) (hj':j<l.length),l.get ⟨j,hj'⟩≠a):l.erase a=l.eraseIdx i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons x l ih=>cases i with
    | zero=>
      change x=a at he
      change (match x==a with | true=>l | false=>x::l.erase a)=l
      rw [beqTrueCF he]
    | succ i=>
      have hi':i<l.length:=unshiftIndexCF l.length i hi
      have hx:x≠a:=hfirst 0 ((nLtIff _ _).mp (zeroC C i)) ((nLtIff _ _).mp (zeroC C l.length))
      have htail:∀ j (hj:j<i) (hj':j<l.length),l.get ⟨j,hj'⟩≠a:=fun j hj hj'=>hfirst (j+1) ((nLtIff _ _).mp (shiftC C i j ((nLtIff _ _).mpr hj))) ((nLtIff _ _).mp (shiftC C l.length j ((nLtIff _ _).mpr hj')))
      change (match x==a with | true=>l | false=>x::l.erase a)=x::l.eraseIdx i
      rw [beqFalseCF hx]
      exact congrArg (List.cons x) (ih i hi' he htail)

theorem takeMemCF {A:Type u}{l:List A}{a:A}{i:Nat}(h:a∈l.take i):a∈l := by
  induction l generalizing i with
  | nil=>cases i <;> exact False.elim (nomatch h)
  | cons x l ih=>cases i with
    | zero=>exact False.elim (nomatch h)
    | succ i=>cases h with | head=>exact List.Mem.head _ | tail _ h=>exact List.Mem.tail _ (ih h)

theorem mapEraseIdxCF {A:Type u}{B:Type v}(f:A→B)(l:List A)(i:Nat):(l.eraseIdx i).map f=(l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil=>rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg (f a::·) (ih i)

section Mul
variable {M:Type u}[Monoid M]
theorem exact_prod_erase_of_comm {l:List M}{a:M}[DecidableEq M](ha:a∈l)(comm:∀ x∈l,∀ y∈l,x*y=y*x):a*(l.erase a).prod=l.prod := by
  obtain ⟨i,hi,he,hfirst⟩:=firstHitPA a l ha
  have ec:=eraseFirstPA a l i hi he hfirst
  rw [ec,←he]
  exact foldEraseCommutePA (·*·) 1 mul_assoc l i hi (fun b hb=>comm _ (basicGetMemPA (unshiftC C) l ⟨i,hi⟩) b (takeMemCF hb))
end Mul
section CommMul
variable {A:Type u}{M:Type v}[CommMonoid M]
theorem exact_prod_erase {a:M}{l:List M}[DecidableEq M](ha:a∈l):a*(l.erase a).prod=l.prod := exact_prod_erase_of_comm ha (fun x _ y _=>mul_comm x y)
theorem exact_prod_map_erase [DecidableEq A](f:A→M){a:A}{l:List A}(ha:a∈l):f a*((l.erase a).map f).prod=(l.map f).prod := by
  obtain ⟨i,hi,he,hfirst⟩:=firstHitPA a l ha
  have ec:=eraseFirstPA a l i hi he hfirst
  have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hi
  have er: f a=(l.map f).get ⟨i,hm⟩ := (congrArg f he).symm.trans (basicMapReadPA (unshiftC C) f l i hi hm)
  rw [ec,mapEraseIdxCF,er]
  exact foldErasePA (·*·) 1 mul_assoc mul_comm (l.map f) i hm
end CommMul
section Add
variable {M:Type u}[AddMonoid M]
theorem exact_sum_erase_of_comm {l:List M}{a:M}[DecidableEq M](ha:a∈l)(comm:∀ x∈l,∀ y∈l,x+y=y+x):a+(l.erase a).sum=l.sum := by
  obtain ⟨i,hi,he,hfirst⟩:=firstHitPA a l ha
  have ec:=eraseFirstPA a l i hi he hfirst
  rw [ec,←he]
  exact foldEraseCommutePA (·+·) 0 add_assoc l i hi (fun b hb=>comm _ (basicGetMemPA (unshiftC C) l ⟨i,hi⟩) b (takeMemCF hb))
end Add
section CommAdd
variable {A:Type u}{M:Type v}[AddCommMonoid M]
theorem exact_sum_erase {a:M}{l:List M}[DecidableEq M](ha:a∈l):a+(l.erase a).sum=l.sum := exact_sum_erase_of_comm ha (fun x _ y _=>add_comm x y)
theorem exact_sum_map_erase [DecidableEq A](f:A→M){a:A}{l:List A}(ha:a∈l):f a+((l.erase a).map f).sum=(l.map f).sum := by
  obtain ⟨i,hi,he,hfirst⟩:=firstHitPA a l ha
  have ec:=eraseFirstPA a l i hi he hfirst
  have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hi
  have er: f a=(l.map f).get ⟨i,hm⟩ := (congrArg f he).symm.trans (basicMapReadPA (unshiftC C) f l i hi hm)
  rw [ec,mapEraseIdxCF,er]
  exact foldErasePA (·+·) 0 add_assoc add_comm (l.map f) i hm
end CommAdd
end Peanlib.ListEraseFold
#print axioms Peanlib.ListEraseFold.exact_prod_erase_of_comm
#print axioms Peanlib.ListEraseFold.exact_sum_erase_of_comm
#print axioms Peanlib.ListEraseFold.exact_prod_erase
#print axioms Peanlib.ListEraseFold.exact_sum_erase
#print axioms Peanlib.ListEraseFold.exact_prod_map_erase
#print axioms Peanlib.ListEraseFold.exact_sum_map_erase