import ListHomFold
open Peanlib.CastListFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListIndexFold
universe u
set_option maxHeartbeats 0

theorem unshiftIndexCF (n i:Nat)(h:i+1<n+1):i<n := (nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr h))
theorem takeStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (unshiftIndexCF l.length i h))
theorem dropStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.drop i=l.get ⟨i,h⟩::l.drop (i+1) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (unshiftIndexCF l.length i h)
theorem takeGE {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.take i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ h))
theorem dropGE {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.drop i=[] := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ h)
theorem setInsidePA {A:Type u}(l:List A)(i:Nat)(a:A)(h:i<l.length):l.set i a=l.take i++(a::l.drop (i+1)) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons x) (ih i (unshiftIndexCF xs.length i h))
theorem setOutsideCF {A:Type u}(l:List A)(i:Nat)(a:A)(h:l.length≤i):l.set i a=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons x xs ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact congrArg (List.cons x) (ih i (Nat.le_of_succ_le_succ h))

theorem foldAppendCF {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l r:List A) : (l++r).foldr op e=op (l.foldr op e) (r.foldr op e) := by
  induction l with
  | nil=>exact (lh _).symm
  | cons a l ih=>exact (congrArg (op a) ih).trans (assoc _ _ _).symm

theorem foldSplitPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(i:Nat) :op ((l.take i).foldr op e) ((l.drop i).foldr op e)=l.foldr op e := by
  induction i with
  | zero=>exact lh _
  | succ i ih=>
    cases Nat.lt_or_ge i l.length with
    | inl h=>
      rw [takeStepPA l i h,foldSnoc op e lh rh assoc,assoc]
      exact (congrArg (op ((l.take i).foldr op e)) (congrArg (fun s:List A=>s.foldr op e) (dropStepPA l i h)).symm).trans ih
    | inr h=>rw [takeGE l (i+1) (Nat.le_trans h (Nat.le_succ i)),dropGE l (i+1) (Nat.le_trans h (Nat.le_succ i))];exact rh _

theorem foldSetPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(i:Nat)(a:A) : (l.set i a).foldr op e=op (op ((l.take i).foldr op e) (if i<l.length then a else e)) ((l.drop (i+1)).foldr op e) := by
  cases Nat.lt_or_ge i l.length with
  | inl h=>rw [if_pos h,setInsidePA l i a h,foldAppendCF op e lh assoc];exact (assoc _ _ _).symm
  | inr h=>rw [if_neg (Nat.not_lt_of_ge h),setOutsideCF l i a h,takeGE l i h,dropGE l (i+1) (Nat.le_trans h (Nat.le_succ i)),rh];exact (rh _).symm

theorem foldInsertPA {A:Type u}(op:A→A→A)(e:A)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(l:List A)(a:A)(i:Nat)(h:i≤l.length):(l.insertIdx i a).foldr op e=op a (l.foldr op e) := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi:i≤xs.length:=Nat.le_of_succ_le_succ (unshiftIndexCF (xs.length+1) i (Nat.succ_le_succ h))
      change op x ((xs.insertIdx i a).foldr op e)=op a (op x (xs.foldr op e))
      exact (congrArg (op x) (ih i hi)).trans ((assoc _ _ _).symm.trans ((congrArg (fun z=>op z (xs.foldr op e)) (comm x a)).trans (assoc _ _ _)))

theorem foldErasePA {A:Type u}(op:A→A→A)(e:A)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(l:List A)(i:Nat)(h:i<l.length):op (l.get ⟨i,h⟩) ((l.eraseIdx i).foldr op e)=l.foldr op e := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi:=unshiftIndexCF xs.length i h
      let a:=xs.get ⟨i,hi⟩
      change op a (op x ((xs.eraseIdx i).foldr op e))=op x (xs.foldr op e)
      exact (assoc _ _ _).symm.trans ((congrArg (fun z=>op z ((xs.eraseIdx i).foldr op e)) (comm a x)).trans ((assoc _ _ _).trans (congrArg (op x) (ih i hi))))

theorem foldTakeInjPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(cancel:∀ a b c,op a b=op a c→b=c)(l t:List A)(h:l.length=t.length)(hp:∀ i≤l.length,(l.take i).foldr op e=(t.take i).foldr op e):l=t := by
  apply basicExtGetPA (shiftC C) (zeroC C) l t h
  intro i hi hj
  have p:=hp (i+1) hi
  rw [takeStepPA l i hi,takeStepPA t i hj,foldSnoc op e lh rh assoc,foldSnoc op e lh rh assoc,hp i (Nat.le_of_lt hi)] at p
  exact cancel _ _ _ p

section Mul
variable {M:Type u}
theorem exact_prod_take_mul_prod_drop [Monoid M](l:List M)(i:Nat):(l.take i).prod*(l.drop i).prod=l.prod := foldSplitPA (·*·) 1 one_mul mul_one mul_assoc l i
theorem exact_prod_take_succ [Monoid M](l:List M)(i:Nat)(h:i<l.length):(l.take (i+1)).prod=(l.take i).prod*l.get ⟨i,h⟩ := (congrArg List.prod (takeStepPA l i h)).trans (foldSnoc (·*·) 1 one_mul mul_one mul_assoc _ _)
theorem exact_prod_set [Monoid M](l:List M)(i:Nat)(a:M):(l.set i a).prod=((l.take i).prod*(if i<l.length then a else 1))*(l.drop (i+1)).prod := foldSetPA (·*·) 1 one_mul mul_one mul_assoc l i a
theorem exact_prod_insertIdx [CommMonoid M]{a:M}{l:List M}{i:Nat}(h:i≤l.length):(l.insertIdx i a).prod=a*l.prod := foldInsertPA (·*·) 1 mul_assoc mul_comm l a i h
theorem exact_mul_prod_eraseIdx [CommMonoid M]{l:List M}{i:Nat}(h:i<l.length):l.get ⟨i,h⟩*(l.eraseIdx i).prod=l.prod := foldErasePA (·*·) 1 mul_assoc mul_comm l i h
theorem exact_eq_of_prod_take_eq [LeftCancelMonoid M]{l t:List M}(h:l.length=t.length)(hp:∀ i≤l.length,(l.take i).prod=(t.take i).prod):l=t := foldTakeInjPA (·*·) 1 one_mul mul_one mul_assoc (fun _ _ _ p=>mul_left_cancel p) l t h hp
end Mul
section Add
variable {M:Type u}
theorem exact_sum_take_add_sum_drop [AddMonoid M](l:List M)(i:Nat):(l.take i).sum+(l.drop i).sum=l.sum := foldSplitPA (·+·) 0 zero_add add_zero add_assoc l i
theorem exact_sum_take_succ [AddMonoid M](l:List M)(i:Nat)(h:i<l.length):(l.take (i+1)).sum=(l.take i).sum+l.get ⟨i,h⟩ := (congrArg List.sum (takeStepPA l i h)).trans (foldSnoc (·+·) 0 zero_add add_zero add_assoc _ _)
theorem exact_sum_set [AddMonoid M](l:List M)(i:Nat)(a:M):(l.set i a).sum=((l.take i).sum+(if i<l.length then a else 0))+(l.drop (i+1)).sum := foldSetPA (·+·) 0 zero_add add_zero add_assoc l i a
theorem exact_sum_insertIdx [AddCommMonoid M]{a:M}{l:List M}{i:Nat}(h:i≤l.length):(l.insertIdx i a).sum=a+l.sum := foldInsertPA (·+·) 0 add_assoc add_comm l a i h
theorem exact_add_sum_eraseIdx [AddCommMonoid M]{l:List M}{i:Nat}(h:i<l.length):l.get ⟨i,h⟩+(l.eraseIdx i).sum=l.sum := foldErasePA (·+·) 0 add_assoc add_comm l i h
theorem exact_eq_of_sum_take_eq [AddLeftCancelMonoid M]{l t:List M}(h:l.length=t.length)(hp:∀ i≤l.length,(l.take i).sum=(t.take i).sum):l=t := foldTakeInjPA (·+·) 0 zero_add add_zero add_assoc (fun _ _ _ p=>add_left_cancel p) l t h hp
end Add
end Peanlib.ListIndexFold
#print axioms Peanlib.ListIndexFold.exact_prod_take_mul_prod_drop
#print axioms Peanlib.ListIndexFold.exact_prod_take_succ
#print axioms Peanlib.ListIndexFold.exact_prod_set
#print axioms Peanlib.ListIndexFold.exact_prod_insertIdx
#print axioms Peanlib.ListIndexFold.exact_mul_prod_eraseIdx
#print axioms Peanlib.ListIndexFold.exact_eq_of_prod_take_eq
#print axioms Peanlib.ListIndexFold.exact_sum_take_add_sum_drop
#print axioms Peanlib.ListIndexFold.exact_sum_take_succ
#print axioms Peanlib.ListIndexFold.exact_sum_set
#print axioms Peanlib.ListIndexFold.exact_sum_insertIdx
#print axioms Peanlib.ListIndexFold.exact_add_sum_eraseIdx
#print axioms Peanlib.ListIndexFold.exact_eq_of_sum_take_eq