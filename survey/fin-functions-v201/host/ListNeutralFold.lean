import ListFilterFold
open Peanlib.ListFilterFold Peanlib.ListIndexFold Peanlib.CastListFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinNatRangeFold
namespace Peanlib.ListNeutralFold
universe u
set_option maxHeartbeats 0

theorem foldAllOfFnPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(n:Nat)(f:Fin n→A)(h:∀ i,f i=e): (List.ofFn f).foldr op e=e := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ofFnSnocPA C n f,foldSnoc op e lh rh assoc,ih _ (fun i=>h i.castSucc),h (Fin.last n)];exact lh _

theorem foldAllPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(h:∀ a∈l,a=e):l.foldr op e=e :=
  (congrArg (fun s:List A=>s.foldr op e) (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l).symm).trans (foldAllOfFnPA op e lh rh assoc l.length l.get (fun i=>h _ (basicGetMemPA (unshiftC C) l i)))

theorem foldFilterOfFnPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(p:A→Bool)(h:∀ a,p a=false→a=e)(n:Nat)(f:Fin n→A): ((List.ofFn f).filter p).foldr op e=(List.ofFn f).foldr op e := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>f i.castSucc);let a:=f (Fin.last n)
    rw [ofFnSnocPA C n f,filterAppendCF,foldSnoc op e lh rh assoc]
    change ((l.filter p)++(match p a with | true=>[a] | false=>[])).foldr op e=op (l.foldr op e) a
    cases hp:p a with
    | false=>change ((l.filter p)++[]).foldr op e=op (l.foldr op e) a;rw [appendNilCF,ih (fun i:Fin n=>f i.castSucc),h a hp];exact (rh _).symm
    | true=>change ((l.filter p)++[a]).foldr op e=op (l.foldr op e) a;rw [foldSnoc op e lh rh assoc,ih (fun i:Fin n=>f i.castSucc)]

theorem foldFilterNeutralPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(p:A→Bool)(h:∀ a,p a=false→a=e)(l:List A): (l.filter p).foldr op e=l.foldr op e :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ foldFilterOfFnPA op e lh rh assoc p h l.length l.get

theorem foldCommuteOfFnPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(n:Nat)(f:Fin n→A)(a:A)(h:∀ i,op a (f i)=op (f i) a):op a ((List.ofFn f).foldr op e)=op ((List.ofFn f).foldr op e) a := by
  induction n with
  | zero=>exact (rh _).trans (lh _).symm
  | succ n ih=>
    rw [ofFnSnocPA C n f,foldSnoc op e lh rh assoc]
    exact (assoc _ _ _).symm.trans ((congrArg (fun z=>op z (f (Fin.last n))) (ih _ (fun i=>h i.castSucc))).trans ((assoc _ _ _).trans ((congrArg (op ((List.ofFn (fun i:Fin n=>f i.castSucc)).foldr op e)) (h (Fin.last n))).trans (assoc _ _ _).symm)))

theorem foldCommutePA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(a:A)(h:∀ b∈l,op a b=op b a):op a (l.foldr op e)=op (l.foldr op e) a :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ foldCommuteOfFnPA op e lh rh assoc l.length l.get a (fun i=>h _ (basicGetMemPA (unshiftC C) l i))

theorem foldInsertCommutePA {A:Type u}(op:A→A→A)(e:A)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(a:A)(i:Nat)(h:i≤l.length)(hcomm:∀ b∈l.take i,op a b=op b a):(l.insertIdx i a).foldr op e=op a (l.foldr op e) := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi:i≤xs.length:=Nat.le_of_succ_le_succ (unshiftIndexCF (xs.length+1) i (Nat.succ_le_succ h))
      have hc:op a x=op x a:=hcomm x (List.Mem.head _)
      have ht:∀ b∈xs.take i,op a b=op b a:=fun b hb=>hcomm b (List.Mem.tail _ hb)
      change op x ((xs.insertIdx i a).foldr op e)=op a (op x (xs.foldr op e))
      exact (congrArg (op x) (ih i hi ht)).trans ((assoc _ _ _).symm.trans ((congrArg (fun z=>op z (xs.foldr op e)) hc.symm).trans (assoc _ _ _)))

theorem foldEraseCommutePA {A:Type u}(op:A→A→A)(e:A)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(i:Nat)(h:i<l.length)(hcomm:∀ b∈l.take i,op (l.get ⟨i,h⟩) b=op b (l.get ⟨i,h⟩)):op (l.get ⟨i,h⟩) ((l.eraseIdx i).foldr op e)=l.foldr op e := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi:=unshiftIndexCF xs.length i h
      let a:=xs.get ⟨i,hi⟩
      have hc:op a x=op x a:=hcomm x (List.Mem.head _)
      have ht:∀ b∈xs.take i,op a b=op b a:=fun b hb=>hcomm b (List.Mem.tail _ hb)
      change op a (op x ((xs.eraseIdx i).foldr op e))=op x (xs.foldr op e)
      exact (assoc _ _ _).symm.trans ((congrArg (fun z=>op z ((xs.eraseIdx i).foldr op e)) hc).trans ((assoc _ _ _).trans (congrArg (op x) (ih i hi ht))))

theorem beqNeutralCF {A:Type u}[BEq A][LawfulBEq A](e a:A)(h:(!(a==e))=false):a=e := by
  cases hb:(a==e) with
  | false=>rw [hb] at h;exact Bool.noConfusion h
  | true=>exact LawfulBEq.eq_of_beq hb

section Mul
variable {M:Type u}[Monoid M]
theorem exact_prod_eq_one {l:List M}(h:∀ a∈l,a=1):l.prod=1 := foldAllPA (·*·) 1 one_mul mul_one mul_assoc l h
theorem exact_prod_filter_bne_one [BEq M][LawfulBEq M](l:List M):(l.filter (fun a=>a != 1)).prod=l.prod := foldFilterNeutralPA (·*·) 1 one_mul mul_one mul_assoc (fun a=>a != 1) (beqNeutralCF (1:M)) l
theorem exact_list_prod_right (l:List M)(a:M)(h:∀ b∈l,Commute a b):Commute a l.prod := foldCommutePA (·*·) 1 one_mul mul_one mul_assoc l a h
theorem exact_list_prod_left (l:List M)(a:M)(h:∀ b∈l,Commute b a):Commute l.prod a := (foldCommutePA (·*·) 1 one_mul mul_one mul_assoc l a (fun b hb=>(h b hb).symm)).symm
theorem exact_prod_insertIdx {l:List M}{a:M}{i:Nat}(h:i≤l.length)(hc:∀ b∈l.take i,Commute a b):(l.insertIdx i a).prod=a*l.prod := foldInsertCommutePA (·*·) 1 mul_assoc l a i h hc
theorem exact_mul_prod_eraseIdx {l:List M}{i:Nat}(h:i<l.length)(hc:∀ b∈l.take i,Commute (l.get ⟨i,h⟩) b):(l.get ⟨i,h⟩)*(l.eraseIdx i).prod=l.prod := foldEraseCommutePA (·*·) 1 mul_assoc l i h hc
end Mul
section Add
variable {M:Type u}[AddMonoid M]
theorem exact_sum_eq_zero {l:List M}(h:∀ a∈l,a=0):l.sum=0 := foldAllPA (·+·) 0 zero_add add_zero add_assoc l h
theorem exact_sum_filter_bne_zero [BEq M][LawfulBEq M](l:List M):(l.filter (fun a=>a != 0)).sum=l.sum := foldFilterNeutralPA (·+·) 0 zero_add add_zero add_assoc (fun a=>a != 0) (beqNeutralCF (0:M)) l
theorem exact_list_sum_right (l:List M)(a:M)(h:∀ b∈l,AddCommute a b):AddCommute a l.sum := foldCommutePA (·+·) 0 zero_add add_zero add_assoc l a h
theorem exact_list_sum_left (l:List M)(a:M)(h:∀ b∈l,AddCommute b a):AddCommute l.sum a := (foldCommutePA (·+·) 0 zero_add add_zero add_assoc l a (fun b hb=>(h b hb).symm)).symm
theorem exact_sum_insertIdx {l:List M}{a:M}{i:Nat}(h:i≤l.length)(hc:∀ b∈l.take i,AddCommute a b):(l.insertIdx i a).sum=a+l.sum := foldInsertCommutePA (·+·) 0 add_assoc l a i h hc
theorem exact_add_sum_eraseIdx {l:List M}{i:Nat}(h:i<l.length)(hc:∀ b∈l.take i,AddCommute (l.get ⟨i,h⟩) b):(l.get ⟨i,h⟩)+(l.eraseIdx i).sum=l.sum := foldEraseCommutePA (·+·) 0 add_assoc l i h hc
end Add
end Peanlib.ListNeutralFold
#print axioms Peanlib.ListNeutralFold.exact_prod_eq_one
#print axioms Peanlib.ListNeutralFold.exact_prod_filter_bne_one
#print axioms Peanlib.ListNeutralFold.exact_list_prod_right
#print axioms Peanlib.ListNeutralFold.exact_list_prod_left
#print axioms Peanlib.ListNeutralFold.exact_prod_insertIdx
#print axioms Peanlib.ListNeutralFold.exact_mul_prod_eraseIdx
#print axioms Peanlib.ListNeutralFold.exact_sum_eq_zero
#print axioms Peanlib.ListNeutralFold.exact_sum_filter_bne_zero
#print axioms Peanlib.ListNeutralFold.exact_list_sum_right
#print axioms Peanlib.ListNeutralFold.exact_list_sum_left
#print axioms Peanlib.ListNeutralFold.exact_sum_insertIdx
#print axioms Peanlib.ListNeutralFold.exact_add_sum_eraseIdx