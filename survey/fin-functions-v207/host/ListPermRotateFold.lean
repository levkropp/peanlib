import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListPermRotateFold
universe u
set_option maxHeartbeats 0

theorem pairwiseAllPA {A:Type u}(R:A→A→Prop)(refl:∀ a,R a a)(symm:∀ a b,R a b→R b a)(l:List A)(h:List.Pairwise R l):∀ a∈l,∀ b∈l,R a b := by
  have hp:∀ (i j:Fin l.length),i.val<j.val→R (l.get i) (l.get j):=(sortPairIndexPA (shiftC C) (unshiftC C) (zeroC C) R l).mp h
  intro a ha b hb
  obtain ⟨i,ei⟩:=basicMemGetPA (shiftC C) (zeroC C) ha
  obtain ⟨j,ej⟩:=basicMemGetPA (shiftC C) (zeroC C) hb
  cases Nat.lt_or_ge i.val j.val with
  | inl hij=>exact ei ▸ ej ▸ hp i j hij
  | inr hji=>
    cases Nat.lt_or_eq_of_le hji with
    | inl hji=>exact ei ▸ ej ▸ symm _ _ (hp j i hji)
    | inr e=>
      have eq:j=i:=Fin.eq_of_val_eq e
      subst j
      exact ei ▸ ej ▸ refl (l.get i)

theorem foldPermAllPA {A:Type u}(op:A→A→A)(e:A)(assoc:∀ a b c,op (op a b) c=op a (op b c)) {l r:List A}(p:l.Perm r)
    (hc:∀ a∈l,∀ b∈l,op a b=op b a):l.foldr op e=r.foldr op e := by
  induction p with
  | nil=>rfl
  | cons a p ih=>exact congrArg (op a) (ih (fun x hx y hy=>hc x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)))
  | swap a b l=>
    have h:op b a=op a b:=hc b (List.Mem.head _) a (List.Mem.tail _ (List.Mem.head _))
    exact (assoc b a _).symm.trans ((congrArg (fun z=>op z (l.foldr op e)) h).trans (assoc a b _))
  | trans p q ihp ihq=>
    exact (ihp hc).trans (ihq (fun a ha b hb=>hc a (permMemPA (shiftC C) (unshiftC C) (zeroC C) p.symm a ha) b (permMemPA (shiftC C) (unshiftC C) (zeroC C) p.symm b hb)))

theorem exact_prod_eq' {M:Type u}[Monoid M]{l r:List M}(h:l.Perm r)(hc:l.Pairwise Commute):l.prod=r.prod :=
  foldPermAllPA (·*·) 1 mul_assoc h (pairwiseAllPA (fun a b:M=>a*b=b*a) (fun _=>rfl) (fun _ _ h=>h.symm) l hc)

theorem exact_sum_eq' {M:Type u}[AddMonoid M]{l r:List M}(h:l.Perm r)(hc:l.Pairwise AddCommute):l.sum=r.sum :=
  foldPermAllPA (·+·) 0 add_assoc h (pairwiseAllPA (fun a b:M=>a+b=b+a) (fun _=>rfl) (fun _ _ h=>h.symm) l hc)

theorem exact_prod_eq {M:Type u}[CommMonoid M]{l r:List M}(h:l.Perm r):l.prod=r.prod :=
  foldPermAllPA (·*·) 1 mul_assoc h (fun a _ b _=>mul_comm a b)

theorem exact_sum_eq {M:Type u}[AddCommMonoid M]{l r:List M}(h:l.Perm r):l.sum=r.sum :=
  foldPermAllPA (·+·) 0 add_assoc h (fun a _ b _=>add_comm a b)

-- Exact stock splitAt implementation, with native prefix/suffix PA transport.
theorem rotGoTakeCF {A:Type u}(orig xs acc:List A)(n:Nat)(h:acc.reverse++xs=orig) :
    (List.splitAt.go orig xs n acc).1=acc.reverse++xs.take n := by
  induction xs generalizing acc n with
  | nil=>cases n <;> exact h.symm
  | cons a xs ih=>cases n with
    | zero=>exact (rotAppendNil _).symm
    | succ n=>
      have h' : (a::acc).reverse++xs=orig := by rw [rotReverseCons,rotAppendAssoc];exact h
      change (List.splitAt.go orig xs n (a::acc)).1=acc.reverse++a::xs.take n
      rw [ih (a::acc) n h',rotReverseCons,rotAppendAssoc]
      rfl

theorem rotGoDropCF {A:Type u}(orig xs acc:List A)(n:Nat) : (List.splitAt.go orig xs n acc).2=xs.drop n := by
  induction xs generalizing n acc with
  | nil=>cases n <;> rfl
  | cons a xs ih=>cases n with | zero=>rfl | succ n=>exact ih (a::acc) n

theorem rotFormCF {A:Type u}(l:List A)(n:Nat):l.rotate n=l.drop (n%l.length)++l.take (n%l.length) := by
  change (List.splitAt.go l l (n%l.length) []).2++(List.splitAt.go l l (n%l.length) []).1=_
  rw [rotGoDropCF,rotGoTakeCF l l [] _ rfl]
  rfl

theorem takeStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr h))))

theorem dropStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.drop i=l.get ⟨i,h⟩::l.drop (i+1) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr h)))

theorem takeGECF {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.take i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ h))

theorem dropGECF {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.drop i=[] := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ h)

theorem takeDropPA {A:Type u}(l:List A)(i:Nat):l.take i++l.drop i=l := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    cases Nat.lt_or_ge i l.length with
    | inl h=>rw [takeStepPA l i h,rotAppendAssoc];exact (congrArg ((l.take i)++·) (dropStepPA l i h).symm).trans ih
    | inr h=>rw [takeGECF l (i+1) (Nat.le_trans h (Nat.le_succ i)),dropGECF l (i+1) (Nat.le_trans h (Nat.le_succ i))];exact rotAppendNil l

theorem foldAppendCF {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l r:List A) : (l++r).foldr op e=op (l.foldr op e) (r.foldr op e) := by
  induction l with
  | nil=>exact (lh _).symm
  | cons a l ih=>exact (congrArg (op a) ih).trans (assoc _ _ _).symm

section GroupRotate
variable {G:Type u}[Group G]
local instance (priority:=10000) cleanInv : Inv G := (groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne : One G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul : Mul G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul

theorem exact_prod_rotate_eq_one_of_prod_eq_one {l:List G}(h:l.prod=1)(n:Nat):(l.rotate n).prod=1 := by
  let k:=n%l.length
  have e:(l.take k).prod*(l.drop k).prod=1:=((foldAppendCF (·*·) 1 one_mul mul_assoc (l.take k) (l.drop k)).symm.trans (congrArg List.prod (takeDropPA l k))).trans h
  have ei:((l.take k).prod)⁻¹=(l.drop k).prod:=left_inv_eq_right_inv (Group.inv_mul_cancel ((l.take k).prod)) e
  calc
    _=(l.drop k++l.take k).prod:=congrArg List.prod (rotFormCF l n)
    _=(l.drop k).prod*(l.take k).prod:=foldAppendCF (·*·) 1 one_mul mul_assoc _ _
    _=((l.take k).prod)⁻¹*(l.take k).prod:=congrArg (·*(l.take k).prod) ei.symm
    _=1:=Group.inv_mul_cancel _
end GroupRotate
end Peanlib.ListPermRotateFold
#print axioms Peanlib.ListPermRotateFold.exact_prod_eq'
#print axioms Peanlib.ListPermRotateFold.exact_sum_eq'
#print axioms Peanlib.ListPermRotateFold.exact_prod_eq
#print axioms Peanlib.ListPermRotateFold.exact_sum_eq
#print axioms Peanlib.ListPermRotateFold.exact_prod_rotate_eq_one_of_prod_eq_one
