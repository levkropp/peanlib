import TakeWhileExact
import Mathlib.Data.List.DropRight
namespace Peanlib.RightWhileExact
open Peanlib.TakeWhileExact
theorem reverseAuxAppend {α:Type u} (l r s:List α) : l.reverseAux (r++s)=l.reverseAux r++s := by
  induction l generalizing r with | nil=>rfl | cons a l ih=>exact ih (a::r)
theorem reverseCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := reverseAuxAppend l [] [a]
theorem reverseAuxComp {α:Type u} (l r s:List α) : (l++r).reverseAux s=r.reverseAux (l.reverseAux s) := by
  induction l generalizing s with | nil=>rfl | cons a l ih=>exact ih (a::s)
theorem reverseAppend {α:Type u} (l r:List α) : (l++r).reverse=r.reverse++l.reverse := (reverseAuxComp l r []).trans (reverseAuxAppend r [] l.reverse)
theorem reverseReverse {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with | nil=>rfl | cons a l ih=>rw [reverseCons,reverseAppend,ih];rfl
theorem reverseInjective {α:Type u} {l r:List α} (h:l.reverse=r.reverse) : l=r := (reverseReverse l).symm.trans ((congrArg List.reverse h).trans (reverseReverse r))
theorem memAppLeft {α:Type u} {a:α} {l r:List α} (h:a∈l) : a∈l++r := by induction h with | head l=>exact .head _ | tail b h ih=>exact .tail _ ih
theorem memAppRight {α:Type u} {a:α} (l:List α) {r:List α} (h:a∈r) : a∈l++r := by induction l with | nil=>exact h | cons b l ih=>exact .tail _ ih
theorem memR {α:Type u} {a:α} {l:List α} (h:a∈l) : a∈l.reverse := by
  induction h with
  | head l=>rw [reverseCons];exact memAppRight _ (.head _)
  | tail b h ih=>rw [reverseCons];exact memAppLeft ih
theorem reverseMem {α:Type u} {a:α} {l:List α} (h:a∈l.reverse) : a∈l := (reverseReverse l) ▸ memR h
theorem allR {α:Type u} (p:α→Bool) (l:List α) : (∀ a∈l.reverse,p a) ↔ ∀ a∈l,p a :=
  ⟨fun h a ha=>h a (memR ha),fun h a ha=>h a (reverseMem ha)⟩
theorem rdropNil (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.rdropWhile p=[]↔∀ a∈l,p a := by
  unfold List.rdropWhile
  constructor
  · intro h;exact (allR p l).mp ((dropNil c p l.reverse).mp (reverseInjective (r:=[]) h))
  · intro h; rw [(dropNil c p l.reverse).mpr ((allR p l).mpr h)];rfl
theorem rtakeSelf (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.rtakeWhile p=l↔∀ a∈l,p a := by
  unfold List.rtakeWhile
  constructor
  · intro h;exact (allR p l).mp ((takeSelf c p l.reverse).mp (reverseInjective (r:=l.reverse) (h.trans (reverseReverse l).symm)))
  · intro h;rw [(takeSelf c p l.reverse).mpr ((allR p l).mpr h),reverseReverse]
theorem rtakeIdem (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : (l.rtakeWhile p).rtakeWhile p=l.rtakeWhile p := by
  apply (rtakeSelf c p _).mpr
  intro x h
  exact memTake p l.reverse x (reverseMem h)
theorem dropIdem (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : (l.dropWhile p).dropWhile p=l.dropWhile p := (dropSelf c p _).mpr (dropHead c p l)
theorem rdropIdem (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : (l.rdropWhile p).rdropWhile p=l.rdropWhile p := by
  unfold List.rdropWhile
  rw [reverseReverse,dropIdem c]
theorem getLastCongr {α:Type u} {l r:List α} (e:l=r) (h:l≠[]) (k:r≠[]) : l.getLast h=r.getLast k := by cases e;rfl
theorem getLastCons {α:Type u} (b:α) (r:List α) (h:b::r≠[]) (k:r≠[]) : (b::r).getLast h=r.getLast k := by cases r with | nil=>exact False.elim (k rfl) | cons a l=>rfl
theorem getLastApp {α:Type u} (l:List α) (a:α) (h:l++[a]≠[]) : (l++[a]).getLast h=a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have nonempty:l++[a]≠[]:=by induction l with | nil=>intro e;cases e | cons x l=>intro e;cases e
    exact (getLastCons b (l++[a]) h nonempty).trans (ih nonempty)
theorem getLastRev {α:Type u} (l:List α) (h:l.reverse≠[]) (hk:0<l.length) : l.reverse.getLast h=l.get ⟨0,hk⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l=>change (a::l).reverse.getLast h=a; have k:l.reverse++[a]≠[]:=fun e=>h ((reverseCons a l).trans e); exact (getLastCongr (reverseCons a l) h k).trans (getLastApp _ _ k)
theorem posLen {α:Type u} (l:List α) (h:l.reverse≠[]) : 0<l.length := by cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact Nat.succ_pos _
theorem rdropLast (c:Cert) {α:Type u} (p:α→Bool) (l:List α) (hl:l.rdropWhile p≠[]) : ¬p ((l.rdropWhile p).getLast hl) := by
  unfold List.rdropWhile at hl ⊢
  rw [getLastRev _ hl (posLen _ hl)]
  exact dropHead c p l.reverse _
theorem rdropSelf (c:Cert) {α:Type u} (p:α→Bool) (l:List α) : l.rdropWhile p=l↔∀ hl:l≠[],¬p (l.getLast hl) := by
  unfold List.rdropWhile
  constructor
  · intro h hl
    have e : l.reverse.dropWhile p=l.reverse:=reverseInjective (h.trans (reverseReverse l).symm)
    have hn : l.reverse.reverse≠[]:=fun z=>hl ((reverseReverse l).symm.trans z)
    have hp:¬p (l.reverse.get ⟨0,posLen l.reverse hn⟩):=(dropSelf c p l.reverse).mp e _
    have z := getLastRev l.reverse hn (posLen l.reverse hn)
    rw [← z] at hp
    have e' : l.reverse.reverse.getLast hn=l.getLast hl := getLastCongr (reverseReverse l) hn hl
    exact fun h=>hp (e'.symm ▸ h)
  · intro h
    have e:(l.reverse).dropWhile p=l.reverse := (dropSelf c p l.reverse).mpr (by
      intro hn
      have nonempty:l.reverse.reverse≠[]:=by
        intro z
        have e:l.reverse=[]:=reverseInjective (r:=[]) z
        exact Nat.not_lt_zero _ (e ▸ hn)
      have hp : l≠[] := fun z=>nonempty ((reverseReverse l).trans z)
      have z := getLastRev l.reverse nonempty hn
      have e' : l.reverse.reverse.getLast nonempty=l.getLast hp := getLastCongr (reverseReverse l) nonempty hp
      exact fun hy=>h hp (e' ▸ (z.symm ▸ hy)))
    rw [e,reverseReverse]
end Peanlib.RightWhileExact
#print axioms Peanlib.RightWhileExact.rdropNil
#print axioms Peanlib.RightWhileExact.rtakeSelf
#print axioms Peanlib.RightWhileExact.rtakeIdem
#print axioms Peanlib.RightWhileExact.dropIdem
#print axioms Peanlib.RightWhileExact.rdropIdem

#print axioms Peanlib.RightWhileExact.rdropLast
#print axioms Peanlib.RightWhileExact.rdropSelf
