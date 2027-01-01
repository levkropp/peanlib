import CastMapPrimePort
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesCardinality
open Peanlib.CloudNatCastMapPrime
universe u
variable {α:Type u} {r:SetRel α α}
set_option linter.unusedSectionVars false
private def zeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
private theorem foldSucc {B:Type u} {n:Nat} (f:Fin (n+1)→B→B) (i:Nat) (hi:i+1≤n+1) (x:B) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
private theorem ofFnSucc {n:Nat} (f:Fin (n+1)→α) : List.ofFn f=f (zeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  foldSucc (fun i x=>f i::x) n (Nat.le_refl _) []
private theorem memFn (n:Nat) (f:Fin n→α) (a:α):a∈List.ofFn f↔∃ i:Fin n,f i=a := by
  refine propagate (fun n=>∀ f:Fin n→α,∀ a:α,a∈List.ofFn f↔∃ i:Fin n,f i=a) ?_ ?_ n f a
  · intro f a;constructor
    · intro h;cases h
    · intro ⟨i,_⟩;exact Fin.elim0 i
  · intro k ih f a
    rw [ofFnSucc]
    constructor
    · intro h
      cases h with
      | head=>exact ⟨zeroIdx k,rfl⟩
      | tail _ h=>
        obtain ⟨i,hi⟩:=(ih (fun j=>f j.succ) a).mp h
        exact ⟨i.succ,hi⟩
    · intro ⟨i,hi⟩
      cases i with
      | mk i ht=>
        cases i with
        | zero=>exact hi ▸ List.Mem.head _
        | succ i=>exact List.Mem.tail _ ((ih (fun j=>f j.succ) a).mpr ⟨⟨i,Nat.lt_of_succ_lt_succ ht⟩,hi⟩)
private abbrev memSeries (s:RelSeries r) (x:α):Prop := ∃ i:Fin (s.length+1),s.toFun i=x
private abbrev subsingletonSeries (s:RelSeries r):Prop := ∀ ⦃x:α⦄,memSeries s x→∀ ⦃y:α⦄,memSeries s y→x=y
private abbrev nontrivialSeries (s:RelSeries r):Prop := ∃ x:α,memSeries s x∧∃ y:α,memSeries s y∧x≠y
theorem zeroSubsingleton {s:RelSeries r} (hs:s.length=0) : subsingletonSeries s := by
  cases s with
  | mk n f step=>
    change n=0 at hs
    subst n
    intro x hx y hy
    have hX := (memFn 1 f x).mpr hx
    have hY := (memFn 1 f y).mpr hy
    have he:=ofFnSucc (f:=f)
    change List.ofFn f=[f (zeroIdx 0)] at he
    rw [he] at hX hY
    have ex:x=f (zeroIdx 0) := by cases hX with
      | head=>rfl
      | tail _ h=>cases h
    have ey:y=f (zeroIdx 0) := by cases hY with
      | head=>rfl
      | tail _ h=>cases h
    exact ex.trans ey.symm
theorem nontrivialNonzero {s:RelSeries r} (h:nontrivialSeries s):s.length≠0 := by
  intro hz
  obtain ⟨x,hx,y,hy,hn⟩:=h
  exact hn (zeroSubsingleton hz hx hy)
theorem nontrivialPositive {s:RelSeries r} (h:nontrivialSeries s):0<s.length :=
  Nat.zero_lt_of_ne_zero (nontrivialNonzero h)
private theorem neighDistinct {s:RelSeries r} [r.IsIrrefl] (h:s.length≠0):nontrivialSeries s := by
  let j:Fin s.length:=⟨0,Nat.zero_lt_of_ne_zero h⟩
  let x:=s.toFun j.castSucc
  let y:=s.toFun j.succ
  refine ⟨x,⟨j.castSucc,rfl⟩,y,⟨j.succ,rfl⟩,?_⟩
  intro e
  have hp:=s.step j
  change (x,y)∈r at hp
  rw [←e] at hp
  exact r.irrefl x hp
theorem nonzeroIff {s:RelSeries r} [r.IsIrrefl]:s.length≠0↔nontrivialSeries s :=
  ⟨neighDistinct,nontrivialNonzero⟩
theorem positiveIff {s:RelSeries r} [r.IsIrrefl]:0<s.length↔nontrivialSeries s :=
  ⟨fun h=>neighDistinct (Nat.ne_of_gt h),nontrivialPositive⟩
theorem zeroIff {s:RelSeries r} [r.IsIrrefl]:s.length=0↔subsingletonSeries s := by
  refine ⟨zeroSubsingleton,?_⟩
  intro h
  cases e:s.length with
  | zero=>rfl
  | succ n=>
    obtain ⟨x,hx,y,hy,hn⟩:=neighDistinct (s:=s) (fun h=>Nat.noConfusion (e.symm.trans h))
    exact False.elim (hn (h hx hy))
end Peanlib.CloudRelSeriesCardinality
#print axioms Peanlib.CloudRelSeriesCardinality.zeroSubsingleton
#print axioms Peanlib.CloudRelSeriesCardinality.nontrivialNonzero
#print axioms Peanlib.CloudRelSeriesCardinality.nontrivialPositive
#print axioms Peanlib.CloudRelSeriesCardinality.nonzeroIff
#print axioms Peanlib.CloudRelSeriesCardinality.positiveIff
#print axioms Peanlib.CloudRelSeriesCardinality.zeroIff
