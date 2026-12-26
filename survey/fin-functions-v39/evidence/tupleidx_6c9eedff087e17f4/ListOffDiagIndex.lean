import FinTupleIndex
import ListNodupCount
import Mathlib.Data.List.OffDiag
namespace Peanlib.ListOffDiagIndex
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.ListNodupCount
theorem shiftBound (c:Cert) {n j:Nat} (h:j<n) : j+1<n+1 :=
  Eq.mp (congrArg (fun z=>z<n+1) (Nat.one_add j))
    (Eq.mp (congrArg (fun z=>1+j<z) (Nat.one_add n)) ((nLtIff _ _).mp (rightBound c 1 n j ((nLtIff _ _).mpr h))))
theorem unshiftBound (c:Cert) {n j:Nat} (h:j+1<n+1) : j<n :=
  (nLtIff _ _).mp (subBound c 1 n (j+1) j (Nat.one_add j)
    ((nLtIff _ _).mpr (Eq.mpr (congrArg (fun z=>j+1<z) (Nat.one_add n)) h)))
theorem zeroNeSucc (c:Cert) (j:Nat) : 0≠j+1 := ltNotEq c 0 (j+1) ((nLtIff _ _).mpr (Nat.succ_pos _))
theorem zipOrigin (c:Cert) {α:Type u} (l:List α) (k:Nat) (a:α) (i:Nat) (h:(a,i)∈l.zipIdx k) :
    ∃ j:Fin l.length,k+j.val=i ∧ l.get j=a := by
  induction l generalizing k with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih=>
    change (a,i)∈(b,k)::l.zipIdx (k+1) at h
    cases h with
    | head=>exact ⟨⟨0,Nat.succ_pos _⟩,rfl,rfl⟩
    | tail _ h' =>
      obtain ⟨j,e,hj⟩:=ih (k+1) h'
      exact ⟨⟨j.val+1,shiftBound c j.isLt⟩,((Nat.add_succ k j.val).trans (Nat.succ_add k j.val).symm).trans e,hj⟩
theorem zipBack (c:Cert) {α:Type u} (l:List α) (k:Nat) (j:Fin l.length) : (l.get j,k+j.val)∈l.zipIdx k := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ j.isLt)
  | cons b l ih=>
    obtain ⟨j,hj⟩:=j
    cases j with
    | zero=>exact List.Mem.head _
    | succ j=>
      have hm:=ih (k+1) ⟨j,unshiftBound c hj⟩
      have he:(k+1)+j=k+(j+1):=(Nat.succ_add k j).trans (Nat.add_succ k j).symm
      exact List.Mem.tail _ ((congrArg (Prod.mk (l.get ⟨j,unshiftBound c hj⟩)) he) ▸ hm)
theorem eraseOrigin (c:Cert) {α:Type u} (l:List α) (k:Nat) (a:α) (h:a∈l.eraseIdx k) :
    ∃ j:Fin l.length,j.val≠k ∧ l.get j=a := by
  induction l generalizing k with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih=>
    cases k with
    | zero=>
      obtain ⟨j,hj⟩:=memIndex l a h
      exact ⟨⟨j.val+1,shiftBound c j.isLt⟩,fun e=>zeroNeSucc c j.val e.symm,hj⟩
    | succ k=>
      change a∈b::l.eraseIdx k at h
      cases h with
      | head=>exact ⟨⟨0,Nat.succ_pos _⟩,zeroNeSucc c k,rfl⟩
      | tail _ h'=>
        obtain ⟨j,hn,e⟩:=ih k h'
        exact ⟨⟨j.val+1,shiftBound c j.isLt⟩,fun h=>hn (Nat.succ.inj h),e⟩
theorem eraseBack (c:Cert) {α:Type u} (l:List α) (k:Nat) (j:Fin l.length) (hn:j.val≠k) : l.get j∈l.eraseIdx k := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ j.isLt)
  | cons b l ih=>
    obtain ⟨j,hj⟩:=j
    cases j with
    | zero=>
      cases k with
      | zero=>exact False.elim (hn rfl)
      | succ k=>exact List.Mem.head _
    | succ j=>
      cases k with
      | zero=>exact getOrigin l ⟨j,unshiftBound c hj⟩
      | succ k=>exact List.Mem.tail _ (ih k ⟨j,unshiftBound c hj⟩ (fun e=>hn (congrArg Nat.succ e)))
theorem appendCases {α:Type u} (l1 l2:List α) (a:α) (h:a∈l1++l2) : a∈l1∨a∈l2 := by
  induction l1 with
  | nil=>exact Or.inr h
  | cons b l1 ih=>
    change a∈b::(l1++l2) at h
    cases h with
    | head=>exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases ih h' with
      | inl h''=>exact Or.inl (List.Mem.tail _ h'')
      | inr h''=>exact Or.inr h''
theorem appendLeftMem {α:Type u} (l1 l2:List α) (a:α) (h:a∈l1) : a∈l1++l2 := by
  induction h with
  | head l=>exact List.Mem.head _
  | tail b h ih=>exact List.Mem.tail _ ih
theorem appendRightMem {α:Type u} (l1 l2:List α) (a:α) (h:a∈l2) : a∈l1++l2 := by
  induction l1 with
  | nil=>exact h
  | cons b l1 ih=>exact List.Mem.tail _ ih
theorem flatOrigin {α:Type u} {β:Type v} (f:α→List β) (l:List α) (b:β) (h:b∈l.flatMap f) : ∃ a∈l,b∈f a := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih=>
    change b∈f a++l.flatMap f at h
    cases appendCases (f a) (l.flatMap f) b h with
    | inl h'=>exact ⟨a,List.Mem.head _,h'⟩
    | inr h'=>obtain ⟨x,hx,hf⟩:=ih h';exact ⟨x,List.Mem.tail _ hx,hf⟩
theorem flatBack {α:Type u} {β:Type v} (f:α→List β) (l:List α) (a:α) (b:β) (h:a∈l) (hb:b∈f a) : b∈l.flatMap f := by
  induction h with
  | head l=>exact appendLeftMem (f a) (l.flatMap f) b hb
  | tail x h ih=>exact appendRightMem (f x) _ b ih
theorem mapOrigin {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a∈l,f a=b := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih =>
    change b∈f a::l.map f at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h' => obtain ⟨x,hx,e⟩:=ih h'; exact ⟨x,List.Mem.tail _ hx,e⟩
theorem mapBack {α:Type u} {β:Type v} (f:α→β) (l:List α) (a:α) (h:a∈l) : f a∈l.map f := by
  induction h with
  | head=>exact List.Mem.head _
  | tail x h ih=>exact List.Mem.tail _ ih
theorem offDiagFin (c:Cert) {α:Type u} (l:List α) (x:α×α) :
    x∈l.offDiag↔∃ i j:Fin l.length,i.val≠j.val ∧ l.get i=x.fst ∧ l.get j=x.snd := by
  let f:α×Nat→List (α×α):=fun p=>(l.eraseIdx p.snd).map (Prod.mk p.fst)
  constructor
  · intro h
    obtain ⟨⟨a,k⟩,hzip,hf⟩:=flatOrigin f (l.zipIdx 0) x h
    obtain ⟨b,hb,e⟩:=mapOrigin (Prod.mk a) (l.eraseIdx k) x hf
    obtain ⟨i,ei,ha⟩:=zipOrigin c l 0 a k hzip
    obtain ⟨j,hj,hval⟩:=eraseOrigin c l k b hb
    have eik : i.val=k := (Nat.zero_add _).symm.trans ei
    exact ⟨i,j,fun he=>hj (he.symm.trans eik),ha.trans (congrArg Prod.fst e),hval.trans (congrArg Prod.snd e)⟩
  · intro h
    obtain ⟨i,j,hn,hi,hj⟩:=h
    have hzip : (l.get i,i.val)∈l.zipIdx 0 := (congrArg (Prod.mk (l.get i)) (Nat.zero_add _)) ▸ zipBack c l 0 i
    have hb:=eraseBack c l i.val j (fun e=>hn e.symm)
    have he : (l.get i,l.get j)=x := Prod.ext hi hj
    exact flatBack f (l.zipIdx 0) (l.get i,i.val) x hzip (he ▸ mapBack (Prod.mk (l.get i)) (l.eraseIdx i.val) (l.get j) hb)
theorem offDiagNat (c:Cert) {α:Type u} (l:List α) (x:α×α) :
    x∈l.offDiag↔∃ (i:Nat) (hi:i<l.length) (j:Nat) (hj:j<l.length),i≠j ∧ l.get ⟨i,hi⟩=x.fst ∧ l.get ⟨j,hj⟩=x.snd := by
  constructor
  · intro h; obtain ⟨i,j,hn,hi,hj⟩:=(offDiagFin c l x).mp h
    exact ⟨i.val,i.isLt,j.val,j.isLt,hn,hi,hj⟩
  · intro h;obtain ⟨i,hi,j,hj,hn,hr,hs⟩:=h
    exact (offDiagFin c l x).mpr ⟨⟨i,hi⟩,⟨j,hj⟩,hn,hr,hs⟩
theorem nodupOffDiagMem (c:Cert) {α:Type u} (l:List α) (h:l.Nodup) (x:α×α) :
    x∈l.offDiag↔x.fst∈l ∧ x.snd∈l ∧ x.fst≠x.snd := by
  constructor
  · intro hh;obtain ⟨i,j,hn,hi,hj⟩:=(offDiagFin c l x).mp hh
    refine ⟨hi ▸ getOrigin l i,hj ▸ getOrigin l j,?_⟩
    intro e
    exact hn (congrArg Fin.val (nodupInjective l h (hi.trans (e.trans hj.symm))))
  · intro hh
    obtain ⟨i,hi⟩:=memIndex l x.fst hh.1
    obtain ⟨j,hj⟩:=memIndex l x.snd hh.2.1
    exact (offDiagFin c l x).mpr ⟨i,j,fun e=>hh.2.2 (hi.symm.trans ((congrArg l.get (Fin.eq_of_val_eq e)).trans hj)),hi,hj⟩
end Peanlib.ListOffDiagIndex
#print axioms Peanlib.ListOffDiagIndex.shiftBound
#print axioms Peanlib.ListOffDiagIndex.unshiftBound
#print axioms Peanlib.ListOffDiagIndex.zeroNeSucc
#print axioms Peanlib.ListOffDiagIndex.zipOrigin
#print axioms Peanlib.ListOffDiagIndex.zipBack
#print axioms Peanlib.ListOffDiagIndex.eraseOrigin
#print axioms Peanlib.ListOffDiagIndex.eraseBack
#print axioms Peanlib.ListOffDiagIndex.appendCases
#print axioms Peanlib.ListOffDiagIndex.appendLeftMem
#print axioms Peanlib.ListOffDiagIndex.appendRightMem
#print axioms Peanlib.ListOffDiagIndex.flatOrigin
#print axioms Peanlib.ListOffDiagIndex.flatBack
#print axioms Peanlib.ListOffDiagIndex.mapOrigin
#print axioms Peanlib.ListOffDiagIndex.mapBack
#print axioms Peanlib.ListOffDiagIndex.offDiagFin
#print axioms Peanlib.ListOffDiagIndex.offDiagNat
#print axioms Peanlib.ListOffDiagIndex.nodupOffDiagMem

