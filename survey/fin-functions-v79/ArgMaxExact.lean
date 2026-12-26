import NatRangeExact
import InitsTailsExact
import Mathlib.Data.List.MinMax
namespace Peanlib.ArgMaxExact
open Peanlib.NatRangeExact Peanlib.InitsTailsExact

theorem stepPresent {α:Type u} (R:α→α→Prop) [DecidableRel R] (o:Option α) (a:α) : ∃ b,List.argAux R o a=some b := by
  cases o with
  | none=>exact ⟨a,rfl⟩
  | some b=>
    by_cases h:R a b
    · exact ⟨a,if_pos h⟩
    · exact ⟨b,if_neg h⟩

theorem foldPresent {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : ∃ b,l.foldl (List.argAux R) (some a)=some b := by
  induction l generalizing a with
  | nil=>exact ⟨a,rfl⟩
  | cons b l ih=>
    obtain ⟨d,e⟩:=stepPresent R (some a) b
    change ∃ x,l.foldl (List.argAux R) (List.argAux R (some a) b)=some x
    rw [e];exact ih d

theorem foldNone (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (o:Option α) : l.foldl (List.argAux R) o=none↔l=[]∧o=none := by
  constructor
  · intro h
    have e:l.length=0:=by
      by_cases zero:l.length=0
      · exact zero
      · have ex:∃ i,i∈List.range l.length:=(nonempty c l.length).mpr zero
        obtain ⟨i,hi⟩:=ex
        cases l with
        | nil=>exact False.elim (nomatch hi)
        | cons a l=>
          obtain ⟨b,e⟩:=stepPresent R o a
          obtain ⟨d,hd⟩:=foldPresent R l b
          change l.foldl (List.argAux R) (List.argAux R o a)=none at h
          rw [e,hd] at h;cases h
    cases l with
    | nil=>exact ⟨rfl,h⟩
    | cons a l=>exact False.elim (Nat.noConfusion e)
  · intro h;rw [h.1,h.2];rfl

theorem foldOrigin (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (o:Option α) (m:α) (h:l.foldl (List.argAux R) o=some m) : o=some m∨∃ (i:Nat) (hi:i<l.length),l.get ⟨i,hi⟩=m := by
  induction l generalizing o with
  | nil=>exact Or.inl h
  | cons a l ih=>
    cases ih (List.argAux R o a) h with
    | inl he=>
      have ha : a=m∨o=some m := by
        cases o with
        | none=>exact Or.inl (Option.some.inj he)
        | some b=>
          change (if R a b then some a else some b)=some m at he
          by_cases h:R a b
          · rw [if_pos h] at he;exact Or.inl (Option.some.inj he)
          · rw [if_neg h] at he;exact Or.inr he
      cases ha with
      | inl he=>exact Or.inr ⟨0,(Peanlib.NatRangeExact.mem c (l.length+1) 0).mp (subsetForward c 1 (l.length+1) (Nat.succ_le_succ (Nat.zero_le _)) (selfSucc c 0)),he⟩
      | inr he=>exact Or.inl he
    | inr he=>
      obtain ⟨i,hi,e⟩:=he
      have hs : i+1<l.length+1 := (cut c (i+1) l.length).mpr (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi))
      exact Or.inr ⟨i+1,hs,e⟩

theorem maxNone (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) : l.argmax f=none↔l=[] := by
  have e:=foldNone c (fun b d:α=>f d<f b) l none
  exact ⟨fun h=>(e.mp h).1,fun h=>e.mpr ⟨h,rfl⟩⟩

theorem minNone (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) : l.argmin f=none↔l=[] := by
  have e:=foldNone c (fun b d:α=>f b<f d) l none
  exact ⟨fun h=>(e.mp h).1,fun h=>e.mpr ⟨h,rfl⟩⟩

theorem maxMem (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) (m:α) (h:m∈l.argmax f) : m∈l := by
  cases foldOrigin c (fun b d:α=>f d<f b) l none m h with
  | inl e=>cases e
  | inr e=>obtain ⟨i,hi,e⟩:=e;exact e ▸ getMem l ⟨i,hi⟩

theorem minMem (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) (m:α) (h:m∈l.argmin f) : m∈l := by
  cases foldOrigin c (fun b d:α=>f b<f d) l none m h with
  | inl e=>cases e
  | inr e=>obtain ⟨i,hi,e⟩:=e;exact e ▸ getMem l ⟨i,hi⟩

theorem improve {α:Type u} (R:α→α→Prop) [DecidableRel R] (tr:IsTrans α R) (l:List α) (a m:α) (h:l.foldl (List.argAux R) (some a)=some m) : m=a∨R m a := by
  induction l generalizing a with
  | nil=>exact Or.inl (Option.some.inj h).symm
  | cons b l ih=>
    change l.foldl (List.argAux R) (if R b a then some b else some a)=some m at h
    by_cases e:R b a
    · rw [if_pos e] at h
      cases ih b h with
      | inl h=>exact Or.inr (h.symm ▸ e)
      | inr h=>exact Or.inr (tr.trans _ _ _ h e)
    · rw [if_neg e] at h;exact ih a h

theorem noBetterInitial {α:Type u} (R:α→α→Prop) [DecidableRel R] (irr:Std.Irrefl R) (tr:IsTrans α R) (l:List α) (a m:α) (h:l.foldl (List.argAux R) (some a)=some m) : ¬R a m := by
  intro hb
  cases improve R tr l a m h with
  | inl e=>exact irr.irrefl a (e ▸ hb)
  | inr e=>exact irr.irrefl a (tr.trans _ _ _ hb e)

theorem currentNoBetter {α:Type u} (R:α→α→Prop) [DecidableRel R] (irr:Std.Irrefl R) (tr:IsTrans α R) (l:List α) (o:Option α) (a m:α) (h:l.foldl (List.argAux R) (List.argAux R o a)=some m) : ¬R a m := by
  cases o with
  | none=>exact noBetterInitial R irr tr l a m h
  | some b=>
    change l.foldl (List.argAux R) (if R a b then some a else some b)=some m at h
    by_cases e:R a b
    · rw [if_pos e] at h;exact noBetterInitial R irr tr l a m h
    · rw [if_neg e] at h
      intro ha
      cases improve R tr l b m h with
      | inl eq=>exact e (eq ▸ ha)
      | inr hg=>exact e (tr.trans _ _ _ ha hg)

theorem indexNoBetter (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (irr:Std.Irrefl R) (tr:IsTrans α R) (l:List α) (o:Option α) (m:α) (h:l.foldl (List.argAux R) o=some m) (i:Nat) (hi:i<l.length) : ¬R (l.get ⟨i,hi⟩) m := by
  induction l generalizing i o with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact currentNoBetter R irr tr l o a m h
    | succ i=>
      have d:=(cut c (i+1) l.length).mp hi
      have e:i<l.length:=d.elim (fun h=>Eq.mp (congrArg (Nat.lt i) h) (Nat.lt_succ_self i)) (fun h=>Nat.lt_trans (Nat.lt_succ_self i) h)
      exact ih (List.argAux R o a) h i e

theorem memberNoBetter (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (irr:Std.Irrefl R) (tr:IsTrans α R) (l:List α) (o:Option α) (a m:α) (ha:a∈l) (hm:m∈l.foldl (List.argAux R) o) : ¬R a m := by
  obtain ⟨i,e⟩:=memGet ha
  exact e ▸ indexNoBetter c R irr tr l o m hm i.val i.isLt

theorem maxNoBetter (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) (a m:α) (ha:a∈l) (hm:m∈l.argmax f) : ¬f m<f a :=
  memberNoBetter c (fun b d=>f d<f b) ⟨fun x=>lt_irrefl (f x)⟩ ⟨fun _ _ _ h1 h2=>lt_trans h2 h1⟩ l none a m ha hm

theorem minNoBetter (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (l:List α) (a m:α) (ha:a∈l) (hm:m∈l.argmin f) : ¬f a<f m :=
  memberNoBetter c (fun b d=>f b<f d) ⟨fun x=>lt_irrefl (f x)⟩ ⟨fun _ _ _ h1 h2=>lt_trans h1 h2⟩ l none a m ha hm

abbrev directPre {β:Type v} [o:LinearOrder β] : Preorder β := o.toPartialOrder.toPreorder

theorem maxLe (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (l:List α) (a m:α) (ha:a∈l) (hm:m∈@List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f l) : @LE.le β directPre.toLE (f a) (f m) := @le_of_not_gt β o _ _ (@maxNoBetter c α β directPre (@LinearOrder.toDecidableLT β o) f l a m ha hm)

theorem minLe (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (l:List α) (a m:α) (ha:a∈l) (hm:m∈@List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f l) : @LE.le β directPre.toLE (f m) (f a) := @le_of_not_gt β o _ _ (@minNoBetter c α β directPre (@LinearOrder.toDecidableLT β o) f l a m ha hm)

#print axioms improve
#print axioms noBetterInitial
#print axioms currentNoBetter
#print axioms indexNoBetter
#print axioms memberNoBetter
#print axioms maxNoBetter
#print axioms minNoBetter
#print axioms maxLe
#print axioms minLe
#print axioms stepPresent
#print axioms foldPresent
#print axioms foldNone
#print axioms foldOrigin
#print axioms maxNone
#print axioms minNone
#print axioms maxMem
#print axioms minMem
end Peanlib.ArgMaxExact
