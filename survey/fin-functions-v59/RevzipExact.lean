import NatRangeExact
import Mathlib.Data.List.Zip
namespace Peanlib.RevzipExact
open Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.NatRangeExact

theorem reverseAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm

theorem reverseLen {α:Type u} (l:List α) : l.reverse.length=l.length := (reverseAuxLen l []).trans (Nat.add_zero _)

theorem reverseAuxAppend {α:Type u} (l r s:List α) : l.reverseAux (r++s)=l.reverseAux r++s := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>exact ih (a::r)
theorem reverseCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := reverseAuxAppend l [] [a]
theorem reverseAuxComp {α:Type u} (l r s:List α) : (l++r).reverseAux s=r.reverseAux (l.reverseAux s) := by
  induction l generalizing s with
  | nil=>rfl
  | cons a l ih=>exact ih (a::s)
theorem reverseAppend {α:Type u} (l r:List α) : (l++r).reverse=r.reverse++l.reverse :=
  (reverseAuxComp l r []).trans (reverseAuxAppend r [] l.reverse)
theorem reverseReverse {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [reverseCons,reverseAppend,ih];rfl
theorem zipTally {α:Type u} {β:Type v} (l:List α) (r:List β) (h:l.length=r.length) : (l.zip r).length=tally unit l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))
theorem zipLen (c:RangeCert) {α:Type u} {β:Type v} (l:List α) (r:List β) (h:l.length=r.length) : (l.zip r).length=l.length :=
  (zipTally l r h).trans (unitIdentity (sumCert c) l.length)

theorem fstFull {α:Type u} {β:Type v} (l:List α) (r:List β) (h:(l.zip r).length=l.length) : (l.zip r).map Prod.fst=l := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg (List.cons a) (ih r (Nat.succ.inj h))
theorem sndFull {α:Type u} {β:Type v} (l:List α) (r:List β) (h:(l.zip r).length=r.length) : (l.zip r).map Prod.snd=r := by
  induction r generalizing l with
  | nil=>cases l <;> rfl
  | cons b r ih=>
    cases l with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons a l=>exact congrArg (List.cons b) (ih l (Nat.succ.inj h))

theorem unzipMap {α:Type u} {β:Type v} (l:List (α×β)) : l.unzip=(l.map Prod.fst,l.map Prod.snd) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    rcases p with ⟨a,b⟩
    change (match l.unzip with | (ls,rs)=>(a::ls,b::rs))= (a::l.map Prod.fst,b::l.map Prod.snd)
    rw [ih]

theorem revzipLen (c:RangeCert) {α:Type u} (l:List α) : l.revzip.length=l.length := zipLen c l l.reverse (reverseLen l).symm
theorem revzipFst (c:RangeCert) {α:Type u} (l:List α) : l.revzip.map Prod.fst=l := fstFull l l.reverse (revzipLen c l)
theorem revzipSnd (c:RangeCert) {α:Type u} (l:List α) : l.revzip.map Prod.snd=l.reverse := sndFull l l.reverse ((revzipLen c l).trans (reverseLen l).symm)
theorem revzipUnzip (c:RangeCert) {α:Type u} (l:List α) : l.revzip.unzip=(l,l.reverse) := (unzipMap l.revzip).trans (congrArg₂ Prod.mk (revzipFst c l) (revzipSnd c l))

theorem zipSnoc {α:Type u} {β:Type v} (l:List α) (r:List β) (a:α) (b:β) (hl:(l.zip r).length=l.length) (hr:(l.zip r).length=r.length) :
    (l++[a]).zip (r++[b])=l.zip r++[(a,b)] := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons y r=>exact False.elim (Nat.noConfusion hr)
  | cons x l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion hl)
    | cons y r=>exact congrArg (List.cons (x,y)) (ih r (Nat.succ.inj hl) (Nat.succ.inj hr))

theorem reverseZip (c:RangeCert) {α:Type u} {β:Type v} (l:List α) (r:List β) (h:l.length=r.length) : (l.zip r).reverse=l.reverse.zip r.reverse := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons y r=>exact False.elim (Nat.noConfusion h)
  | cons x l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons y r=>
      have e:=Nat.succ.inj h
      have er:l.reverse.length=r.reverse.length := (reverseLen l).trans (e.trans (reverseLen r).symm)
      have hz:=zipLen c l.reverse r.reverse er
      change ((x,y)::l.zip r).reverse=(x::l).reverse.zip (y::r).reverse
      rw [reverseCons,reverseCons,reverseCons,ih r e]
      exact (zipSnoc l.reverse r.reverse x y hz (hz.trans er)).symm

theorem reverseRevzip (c:RangeCert) {α:Type u} (l:List α) : l.revzip.reverse=l.reverse.revzip := reverseZip c l l.reverse (reverseLen l).symm

theorem swapFull {α:Type u} {β:Type v} (l:List α) (r:List β) (h:(l.zip r).length=l.length) (g:(l.zip r).length=r.length) :
    (l.zip r).map Prod.swap=r.zip l := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons y r=>exact False.elim (Nat.noConfusion g)
  | cons x l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons y r=>exact congrArg (List.cons (y,x)) (ih r (Nat.succ.inj h) (Nat.succ.inj g))

theorem swapRevzip (c:RangeCert) {α:Type u} (l:List α) : l.revzip.map Prod.swap=l.reverse.revzip := by
  have h:=revzipLen c l
  have e:=swapFull l l.reverse h (h.trans (reverseLen l).symm)
  change (l.zip l.reverse).map Prod.swap=l.reverse.zip l.reverse.reverse
  rw [reverseReverse];exact e
end Peanlib.RevzipExact
#print axioms Peanlib.RevzipExact.reverseAuxLen
#print axioms Peanlib.RevzipExact.reverseLen
#print axioms Peanlib.RevzipExact.reverseAuxAppend
#print axioms Peanlib.RevzipExact.reverseCons
#print axioms Peanlib.RevzipExact.reverseAuxComp
#print axioms Peanlib.RevzipExact.reverseAppend
#print axioms Peanlib.RevzipExact.reverseReverse
#print axioms Peanlib.RevzipExact.zipTally
#print axioms Peanlib.RevzipExact.zipLen
#print axioms Peanlib.RevzipExact.fstFull
#print axioms Peanlib.RevzipExact.sndFull
#print axioms Peanlib.RevzipExact.unzipMap
#print axioms Peanlib.RevzipExact.revzipLen
#print axioms Peanlib.RevzipExact.revzipFst
#print axioms Peanlib.RevzipExact.revzipSnd
#print axioms Peanlib.RevzipExact.revzipUnzip
#print axioms Peanlib.RevzipExact.zipSnoc
#print axioms Peanlib.RevzipExact.reverseZip
#print axioms Peanlib.RevzipExact.reverseRevzip
#print axioms Peanlib.RevzipExact.swapFull
#print axioms Peanlib.RevzipExact.swapRevzip