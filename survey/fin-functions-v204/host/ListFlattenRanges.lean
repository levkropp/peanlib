import ListSingleCountFold
open Peanlib.ListIndexFold Peanlib.ListHomFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinNatRangeFold
namespace Peanlib.ListFlattenRanges
universe u v
set_option maxHeartbeats 0

theorem appendNilCF {A:Type u}(l:List A):l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih
theorem appendAssocCF {A:Type u}(l r s:List A):(l++r)++s=l++(r++s):=by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

theorem takeDropPA {A:Type u}(l:List A)(i:Nat):l.take i++l.drop i=l := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    cases Nat.lt_or_ge i l.length with
    | inl h=>rw [takeStepPA l i h,appendAssocCF];exact ((congrArg ((l.take i)++·) (dropStepPA l i h).symm).trans ih)
    | inr h=>rw [takeGE l (i+1) (Nat.le_trans h (Nat.le_succ i)),dropGE l (i+1) (Nat.le_trans h (Nat.le_succ i))];exact appendNilCF l

theorem flattenAppendCF {A:Type u}(l r:List (List A)):(l++r).flatten=l.flatten++r.flatten := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (congrArg (a++·) ih).trans (appendAssocCF a l.flatten r.flatten).symm

theorem flattenMapMapCF {A:Type u}{B:Type v}(f:A→B)(l:List (List A)):(l.map (List.map f)).flatten=l.flatten.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (congrArg ((a.map f)++·) ih).trans (mapAppendCF f a l.flatten).symm

theorem natSumLenCF {A:Type u}(l:List (List A)):l.flatten.length=(l.map List.length).foldr Nat.add 0 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (rotAppendLen a l.flatten).trans (congrArg (a.length+·) ih)

theorem mapTakeCF {A:Type u}{B:Type v}(f:A→B)(l:List A)(i:Nat):(l.map f).take i=(l.take i).map f := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg (f a::·) (ih i)

theorem takeAtAppendCF {A:Type u}(l r:List A):(l++r).take l.length=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

theorem dropAtAppendCF {A:Type u}(l r:List A):(l++r).drop l.length=r := by induction l with | nil=>rfl | cons a l ih=>exact ih

theorem flattenPrefixPA {A:Type u}(l:List (List A))(i:Nat):l.flatten=(l.take i).flatten++(l.drop i).flatten :=
  (congrArg List.flatten (takeDropPA l i).symm).trans (flattenAppendCF (l.take i) (l.drop i))

theorem exact_take_sum_flatten {A:Type u}(l:List (List A))(i:Nat):l.flatten.take (((l.map List.length).take i).foldr Nat.add 0)=(l.take i).flatten := by
  rw [mapTakeCF,←natSumLenCF,flattenPrefixPA l i];exact takeAtAppendCF _ _

theorem exact_drop_sum_flatten {A:Type u}(l:List (List A))(i:Nat):l.flatten.drop (((l.map List.length).take i).foldr Nat.add 0)=(l.drop i).flatten := by
  rw [mapTakeCF,←natSumLenCF,flattenPrefixPA l i];exact dropAtAppendCF _ _

theorem exact_drop_take_succ_flatten_eq_getElem {A:Type u}(l:List (List A))(i:Nat)(h:i<l.length): (l.flatten.take (((l.map List.length).take (i+1)).foldr Nat.add 0)).drop (((l.map List.length).take i).foldr Nat.add 0)=l.get ⟨i,h⟩ := by
  rw [exact_take_sum_flatten,mapTakeCF,←natSumLenCF,takeStepPA l i h,flattenAppendCF]
  exact (dropAtAppendCF (l.take i).flatten [l.get ⟨i,h⟩].flatten).trans (appendNilCF _)

theorem rangeOfFnPA (n:Nat):List.range n=List.ofFn (fun i:Fin n=>i.val) :=
  (Peanlib.ListSingleCountFold.mapIdCF (List.range n)).symm.trans (rangeMapOfFn n id)

theorem rangeSnocPA (n:Nat):List.range (n+1)=List.range n++[n] :=
  (rangeOfFnPA (n+1)).trans ((ofFnSnocPA C n (fun i:Fin (n+1)=>i.val)).trans (congrArg (·++[n]) (rangeOfFnPA n).symm))

theorem rangeAddPA (a b:Nat):List.range (a+b)=List.range a++(List.range b).map (a+·) := by
  induction b with
  | zero=>exact (appendNilCF _).symm
  | succ b ih=>change List.range ((a+b)+1)=List.range a++(List.range (b+1)).map (a+·);rw [rangeSnocPA (a+b),rangeSnocPA b,mapAppendCF,ih];exact appendAssocCF _ _ _

theorem exact_ranges_flatten (l:List Nat):l.ranges.flatten=List.range (l.foldr Nat.add 0) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change List.range a++(l.ranges.map (List.map (a+·))).flatten=List.range (a+l.foldr Nat.add 0)
    rw [flattenMapMapCF,ih,rangeAddPA]

theorem memAppendCF {A:Type u}(a:A)(l r:List A):a∈l++r↔a∈l∨a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun k=>False.elim (nomatch k)) id⟩
  | cons x l ih=>
    constructor
    · intro h;cases h with | head=>exact Or.inl (List.Mem.head _) | tail _ h=>exact (ih.mp h).elim (fun h=>Or.inl (List.Mem.tail _ h)) Or.inr
    · intro h;cases h with
      | inl h=>cases h with | head=>exact List.Mem.head _ | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail _ (ih.mpr (Or.inr h))

theorem memFlattenCF {A:Type u}(a:A)(l:List (List A)):a∈l.flatten↔∃ s∈l,a∈s := by
  induction l with
  | nil=>exact ⟨fun h=>False.elim (nomatch h),fun ⟨s,h,_⟩=>False.elim (nomatch h)⟩
  | cons x l ih=>
    constructor
    · intro h
      have hh: a∈x++l.flatten:=h
      cases (memAppendCF a x l.flatten).mp hh with
      | inl hx=>exact ⟨x,List.Mem.head _,hx⟩
      | inr hx=>obtain ⟨s,hs,ha⟩:=ih.mp hx;exact ⟨s,List.Mem.tail _ hs,ha⟩
    · intro ⟨s,hs,ha⟩
      change a∈x++l.flatten
      apply (memAppendCF a x l.flatten).mpr
      cases hs with | head=>exact Or.inl ha | tail _ hs=>exact Or.inr (ih.mpr ⟨s,hs,ha⟩)

theorem rangeMemPA (n a:Nat):a∈List.range n↔a<n := by
  rw [rangeOfFnPA]
  exact (ofFnMemPA (shiftC C) (unshiftC C) (zeroC C) n (fun i:Fin n=>i.val) a).trans ⟨fun ⟨i,e⟩=>e ▸ i.isLt,fun h=>⟨⟨a,h⟩,rfl⟩⟩

theorem exact_mem_mem_ranges_iff_lt_sum (l:List Nat){n:Nat}:(∃ s∈l.ranges,n∈s)↔n<l.foldr Nat.add 0 := by
  have h:= (memFlattenCF n l.ranges).symm
  rw [exact_ranges_flatten] at h
  exact h.trans (rangeMemPA _ n)

theorem subAppendLeftCF {A:Type u}(l r:List A):l.Sublist (l++r) := by
  induction l with
  | nil=>exact List.nil_sublist _
  | cons a l ih=>exact List.Sublist.cons_cons a ih

theorem subAppendRightCF {A:Type u}(l r:List A):r.Sublist (l++r) := by
  induction l with
  | nil=>exact List.Sublist.refl _
  | cons a l ih=>exact List.Sublist.cons a ih

theorem memberFlattenSubCF {A:Type u}{s:List A}{l:List (List A)}(h:s∈l):s.Sublist l.flatten := by
  induction h with
  | head l=>exact subAppendLeftCF _ _
  | tail x h ih=>exact ih.trans (subAppendRightCF _ _)

theorem subNodupCF {A:Type u}{l r:List A}(h:l.Sublist r)(nr:r.Nodup):l.Nodup := by
  induction h with
  | slnil=>exact List.Pairwise.nil
  | cons a h ih=>cases nr with | cons _ nr=>exact ih nr
  | cons_cons a h ih=>cases nr with
    | cons hc nr=>exact List.Pairwise.cons (fun b hb=>hc b (h.subset hb)) (ih nr)

theorem rangeNodupPA (n:Nat):(List.range n).Nodup :=
  (rangeOfFnPA n).symm ▸ (finRangeOfFnNodupPA (shiftC C) (unshiftC C) (zeroC C) n (fun i:Fin n=>i.val)).mpr (fun _ _ e=>Fin.eq_of_val_eq e)

theorem exact_ranges_nodup {l s:List Nat}(h:s∈l.ranges):s.Nodup :=
  subNodupCF (memberFlattenSubCF h) ((exact_ranges_flatten l).symm ▸ rangeNodupPA (l.foldr Nat.add 0))
end Peanlib.ListFlattenRanges
#print axioms Peanlib.ListFlattenRanges.exact_take_sum_flatten
#print axioms Peanlib.ListFlattenRanges.exact_drop_sum_flatten
#print axioms Peanlib.ListFlattenRanges.exact_drop_take_succ_flatten_eq_getElem
#print axioms Peanlib.ListFlattenRanges.exact_ranges_flatten
#print axioms Peanlib.ListFlattenRanges.exact_ranges_nodup
#print axioms Peanlib.ListFlattenRanges.exact_mem_mem_ranges_iff_lt_sum