import ListIndexFold
open Peanlib.ListIndexFold Peanlib.CastListFold
namespace Peanlib.ListZipFold
universe u
set_option maxHeartbeats 0

theorem leUnshiftPA (n m:Nat)(h:n+1≤m+1):n≤m := Nat.le_of_succ_le_succ (unshiftIndexCF (m+1) n (Nat.succ_le_succ h))

theorem zipLenGePA {A:Type u}(op:A→A→A)(l r:List A)(n:Nat)(hl:n≤l.length)(hr:n≤r.length):n≤(List.zipWith op l r).length := by
  induction n generalizing l r with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ hl)
    | cons a l=>
      cases r with
      | nil=>exact False.elim (Nat.not_succ_le_zero _ hr)
      | cons b r=>exact Nat.succ_le_succ (ih l r (leUnshiftPA n l.length hl) (leUnshiftPA n r.length hr))

theorem zipLenLeftPA {A:Type u}(op:A→A→A)(l r:List A)(h:l.length≤r.length):(List.zipWith op l r).length=l.length := by
  induction l generalizing r with
  | nil=>cases r <;> rfl
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons b r=>exact congrArg Nat.succ (ih r (leUnshiftPA l.length r.length h))

theorem zipLenRightPA {A:Type u}(op:A→A→A)(l r:List A)(h:r.length≤l.length):(List.zipWith op l r).length=r.length := by
  induction r generalizing l with
  | nil=>cases l <;> rfl
  | cons b r ih=>cases l with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a l=>exact congrArg Nat.succ (ih l (leUnshiftPA r.length l.length h))

theorem zipReadPA {A:Type u}(op:A→A→A)(l r:List A)(i:Nat)(hl:i<l.length)(hr:i<r.length)(hz:i<(List.zipWith op l r).length): (List.zipWith op l r).get ⟨i,hz⟩=op (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ hr)
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i (unshiftIndexCF l.length i hl) (unshiftIndexCF r.length i hr) (unshiftIndexCF (List.zipWith op l r).length i hz)

theorem swapMiddleCF {A:Type u}(op:A→A→A)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(a b c d:A):op (op a b) (op c d)=op (op a c) (op b d) :=
  (assoc _ _ _).trans ((congrArg (op a) (assoc b c d).symm).trans ((congrArg (fun v=>op a (op v d)) (comm b c)).trans ((congrArg (op a) (assoc c b d)).trans (assoc _ _ _).symm)))

theorem foldZipPrefixPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(l r:List A)(n:Nat)(hl:n≤l.length)(hr:n≤r.length):op ((l.take n).foldr op e) ((r.take n).foldr op e)=((List.zipWith op l r).take n).foldr op e := by
  induction n with
  | zero=>exact lh _
  | succ n ih=>
    have hl':n<l.length:=hl;have hr':n<r.length:=hr
    have hz:n<(List.zipWith op l r).length:=zipLenGePA op l r (n+1) hl hr
    rw [takeStepPA l n hl',takeStepPA r n hr',takeStepPA (List.zipWith op l r) n hz,foldSnoc op e lh rh assoc,foldSnoc op e lh rh assoc,foldSnoc op e lh rh assoc,zipReadPA op l r n hl' hr' hz]
    exact (swapMiddleCF op assoc comm _ _ _ _).trans (congrArg (fun x=>op x (op (l.get ⟨n,hl'⟩) (r.get ⟨n,hr'⟩))) (ih (Nat.le_of_lt hl') (Nat.le_of_lt hr')))

theorem foldZipFullPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(l r:List A):op (l.foldr op e) (r.foldr op e)=op (op ((List.zipWith op l r).foldr op e) ((l.drop r.length).foldr op e)) ((r.drop l.length).foldr op e) := by
  cases Nat.le_total l.length r.length with
  | inl h=>
    have p:=foldZipPrefixPA op e lh rh assoc comm l r l.length (Nat.le_refl _) h
    rw [takeGE l l.length (Nat.le_refl _),takeGE (List.zipWith op l r) l.length (Nat.le_of_eq (zipLenLeftPA op l r h))] at p
    rw [dropGE l r.length h]
    change op (l.foldr op e) (r.foldr op e)=op (op ((List.zipWith op l r).foldr op e) e) ((r.drop l.length).foldr op e)
    rw [rh,←p,assoc,foldSplitPA op e lh rh assoc r l.length]
  | inr h=>
    have p:=foldZipPrefixPA op e lh rh assoc comm l r r.length h (Nat.le_refl _)
    rw [takeGE r r.length (Nat.le_refl _),takeGE (List.zipWith op l r) r.length (Nat.le_of_eq (zipLenRightPA op l r h))] at p
    rw [dropGE r l.length h]
    change op (l.foldr op e) (r.foldr op e)=op (op ((List.zipWith op l r).foldr op e) ((l.drop r.length).foldr op e)) e
    rw [rh,←p]
    calc
      _=op (op ((l.take r.length).foldr op e) ((l.drop r.length).foldr op e)) (r.foldr op e) := congrArg (fun x=>op x (r.foldr op e)) (foldSplitPA op e lh rh assoc l r.length).symm
      _=_ := (assoc _ _ _).trans ((congrArg (op ((l.take r.length).foldr op e)) (comm ((l.drop r.length).foldr op e) (r.foldr op e))).trans (assoc _ _ _).symm)

theorem exact_prod_mul_prod_eq_prod_zipWith_mul_prod_drop {M:Type u}[CommMonoid M](l r:List M): l.prod*r.prod=(List.zipWith (·*·) l r).prod*(l.drop r.length).prod*(r.drop l.length).prod := foldZipFullPA (·*·) 1 one_mul mul_one mul_assoc mul_comm l r
theorem exact_prod_mul_prod_eq_prod_zipWith_of_length_eq {M:Type u}[CommMonoid M](l r:List M)(h:l.length=r.length): l.prod*r.prod=(List.zipWith (·*·) l r).prod := by
  rw [exact_prod_mul_prod_eq_prod_zipWith_mul_prod_drop,dropGE l r.length (Nat.le_of_eq h),dropGE r l.length (Nat.le_of_eq h.symm)];exact (congrArg (·*1) (mul_one _)).trans (mul_one _)
theorem exact_sum_add_sum_eq_sum_zipWith_add_sum_drop {M:Type u}[AddCommMonoid M](l r:List M): l.sum+r.sum=(List.zipWith (·+·) l r).sum+(l.drop r.length).sum+(r.drop l.length).sum := foldZipFullPA (·+·) 0 zero_add add_zero add_assoc add_comm l r
theorem exact_sum_add_sum_eq_sum_zipWith_of_length_eq {M:Type u}[AddCommMonoid M](l r:List M)(h:l.length=r.length): l.sum+r.sum=(List.zipWith (·+·) l r).sum := by
  rw [exact_sum_add_sum_eq_sum_zipWith_add_sum_drop,dropGE l r.length (Nat.le_of_eq h),dropGE r l.length (Nat.le_of_eq h.symm)];exact (congrArg (·+0) (add_zero _)).trans (add_zero _)
end Peanlib.ListZipFold
#print axioms Peanlib.ListZipFold.exact_prod_mul_prod_eq_prod_zipWith_mul_prod_drop
#print axioms Peanlib.ListZipFold.exact_prod_mul_prod_eq_prod_zipWith_of_length_eq
#print axioms Peanlib.ListZipFold.exact_sum_add_sum_eq_sum_zipWith_add_sum_drop
#print axioms Peanlib.ListZipFold.exact_sum_add_sum_eq_sum_zipWith_of_length_eq