import ListDropRightExact
import RevzipExact
import Mathlib.Data.Multiset.NatAntidiagonal
namespace Peanlib.ListDropRightExtra
open Peanlib.NatRangeExact Peanlib.TakeBoundaryExact Peanlib.ListDropRightExact Peanlib.RevzipExact Peanlib.ReplicateExact
theorem dropPrefix {α:Type u} (l r:List α) : (l++r).drop l.length=r := by induction l with | nil=>rfl | cons a l ih=>exact ih
theorem split {α:Type u} (l:List α) (k:Nat) : l.take k++l.drop k=l := by
  induction l generalizing k with | nil=>cases k <;> rfl | cons a l ih=>cases k with | zero=>rfl | succ k=>exact congrArg (List.cons a) (ih k)
theorem appAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by
  induction a with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem dropAppend (c:RangeCert) {α:Type u} (l r:List α) (k:Nat) (h:k≤l.length) : (l++r).drop k=l.drop k++r := by
  have e : (l.take k).length=k := (takeLen c l k).trans (Nat.min_eq_left h)
  calc
    (l++r).drop k=((l.take k++l.drop k)++r).drop k:=congrArg (fun a=>(a++r).drop k) (split l k).symm
    _=(l.take k++(l.drop k++r)).drop k:=congrArg (fun a:List α=>a.drop k) (appAssoc (l.take k) (l.drop k) r)
    _=(l.take k++(l.drop k++r)).drop (l.take k).length:=congrArg (fun i=>(l.take k++(l.drop k++r)).drop i) e.symm
    _=l.drop k++r:=dropPrefix _ _
theorem rtakeConcat (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (x:α) : (l++[x]).rtake (n+1)=l.rtake n++[x] := by
  unfold List.rtake
  rw [appendLen]
  change (l++[x]).drop ((l.length+1)-(n+1))=l.drop (l.length-n)++[x]
  rw [Nat.succ_sub_succ]
  exact dropAppend c l [x] _ (subLe _ _)
theorem rdReverseAux (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.reverse.rdrop n=(l.drop n).reverse := by
  induction l generalizing n with
  | nil=>unfold List.rdrop;change ([]:List α).take (0-n)=(_ : List α);rw [Nat.zero_sub];cases n <;> rfl
  | cons a l ih=>cases n with
    | zero=>exact rdropZero c _
    | succ n=>rw [reverseCons,rdropConcat c,ih];rfl
theorem rtReverseAux (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.reverse.rtake n=(l.take n).reverse := by
  induction l generalizing n with
  | nil=>unfold List.rtake;change ([]:List α).drop (0-n)=(_ : List α);rw [Nat.zero_sub];cases n <;> rfl
  | cons a l ih=>cases n with
    | zero=>exact rtakeZero c _
    | succ n=>rw [reverseCons,rtakeConcat c,ih];exact (reverseCons a (l.take n)).symm
theorem rdReverse (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.rdrop n=(l.reverse.drop n).reverse := (congrArg (fun a=>a.rdrop n) (reverseReverse l).symm).trans (rdReverseAux c l.reverse n)
theorem rtReverse (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.rtake n=(l.reverse.take n).reverse := (congrArg (fun a=>a.rtake n) (reverseReverse l).symm).trans (rtReverseAux c l.reverse n)

theorem mapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih
theorem antiCard (c:RangeCert) (n:Nat) : (List.Nat.antidiagonal n).length=n+1 := (mapLen _ _).trans (Peanlib.NatRangeExact.card c _)
theorem mapMember {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) : b∈l.map f↔∃ a,a∈l∧f a=b := by
  induction l with
  | nil=>exact ⟨fun h=>False.elim (nomatch h),fun ⟨a,h,_⟩=>False.elim (nomatch h)⟩
  | cons a l ih=>
    constructor
    · intro h;cases h with
      | head=>exact ⟨a,.head _,rfl⟩
      | tail _ h=>obtain ⟨x,h,e⟩:=ih.mp h;exact ⟨x,.tail _ h,e⟩
    · intro ⟨x,h,e⟩;cases h with
      | head=>exact e ▸ List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih.mpr ⟨x,h,e⟩)
theorem subAdd {x n:Nat} (h:x≤n) : x+(n-x)=n := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  subst n
  rw [Nat.add_comm x k,cancelApp,Nat.add_comm k x]
theorem antiMember (c:RangeCert) {n:Nat} {x:Nat×Nat} : x∈List.Nat.antidiagonal n↔x.1+x.2=n := by
  unfold List.Nat.antidiagonal
  have equiv := mapMember (fun i:Nat=>(i,n-i)) (List.range (n+1)) x
  constructor
  · intro hx; obtain ⟨i,hi,e⟩:=equiv.mp hx
    subst x
    exact subAdd (Nat.le_of_lt_succ ((Peanlib.NatRangeExact.mem c _ _).mp hi))
  · intro h
    apply equiv.mpr; refine ⟨x.1,(Peanlib.NatRangeExact.mem c _ _).mpr (Nat.lt_succ_of_le (h ▸ Nat.le_add_right x.1 x.2)),?_⟩
    have hx : n-x.1=x.2:=by rw [←h,Nat.add_comm,cancelApp]
    exact Prod.ext rfl (hx)
theorem mapNodup {α:Type u} {β:Type v} (f:α→β) (inj:Function.Injective f) (l:List α) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>cases h with
    | cons h hrest=>
      refine List.Pairwise.cons ?_ (ih hrest)
      intro y hy he
      obtain ⟨x,hx,e⟩:=(mapMember f l y).mp hy
      exact h x hx (inj (he.trans e.symm))
theorem antiNodup (c:RangeCert) (n:Nat) : (List.Nat.antidiagonal n).Nodup := mapNodup (fun i:Nat=>(i,n-i)) (fun _ _ e=>congrArg Prod.fst e) _ (Peanlib.NatRangeExact.nodup c _)
end Peanlib.ListDropRightExtra
#print axioms Peanlib.ListDropRightExtra.rtakeConcat
#print axioms Peanlib.ListDropRightExtra.rdReverse
#print axioms Peanlib.ListDropRightExtra.rtReverse
#print axioms Peanlib.ListDropRightExtra.antiCard
#print axioms Peanlib.ListDropRightExtra.antiMember
#print axioms Peanlib.ListDropRightExtra.antiNodup
