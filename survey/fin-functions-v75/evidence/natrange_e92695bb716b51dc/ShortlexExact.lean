import NatRangeExact
import ReplicateExact
import Mathlib.Data.List.Shortlex
namespace Peanlib.ShortlexExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact

theorem prodLexDef {α:Type u} {β:Type v} (R:α→α→Prop) (S:β→β→Prop) (p q:α×β) : Prod.Lex R S p q ↔ R p.1 q.1∨p.1=q.1∧S p.2 q.2 := by
  cases p with
  | mk a b=>
    cases q with
    | mk d e=>
      constructor
      · intro h;cases h with | left _ _ h=>exact Or.inl h | right _ h=>exact Or.inr ⟨rfl,h⟩
      · intro h;cases h with | inl h=>exact .left _ _ h | inr h=>obtain ⟨h,s⟩:=h;change a=d at h;subst d;exact .right _ s

theorem shortDef {α:Type u} (R:α→α→Prop) (l r:List α) : List.Shortlex R l r ↔ l.length<r.length ∨ l.length=r.length∧List.Lex R l r := prodLexDef (·<·) (List.Lex R) (l.length,l) (r.length,r)

theorem ofLength {α:Type u} (R:α→α→Prop) (l r:List α) (h:l.length<r.length) : List.Shortlex R l r := (shortDef R l r).mpr (Or.inl h)

theorem ofLex {α:Type u} (R:α→α→Prop) (l r:List α) (e:l.length=r.length) (h:List.Lex R l r) : List.Shortlex R l r := (shortDef R l r).mpr (Or.inr ⟨e,h⟩)

theorem iffLex (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r:List α) (e:l.length=r.length) : List.Shortlex R l r↔List.Lex R l r := by
  refine ⟨?_,ofLex R l r e⟩
  intro h
  cases (shortDef R l r).mp h with
  | inr h=>exact h.2
  | inl h=>exact False.elim (notSelf c l.length (Eq.mpr (congrArg (fun n=>l.length∈List.range n) e) ((Peanlib.NatRangeExact.mem c r.length l.length).mpr h)))

theorem lexCons {α:Type u} (R:α→α→Prop) [Std.Irrefl R] (a:α) (l r:List α) : List.Lex R (a::l) (a::r)↔List.Lex R l r := by
  constructor
  · intro h;cases h with | rel h=>exact False.elim (Std.Irrefl.irrefl a h) | cons h=>exact h
  · exact List.Lex.cons

theorem shortCons (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Irrefl R] (a:α) (l r:List α) : List.Shortlex R (a::l) (a::r)↔List.Shortlex R l r := by
  constructor
  · intro h;cases (shortDef R (a::l) (a::r)).mp h with
    | inl h=>
      have split:=(cut c (l.length+1) r.length).mp h
      exact ofLength R l r (split.elim (fun e=>Eq.mp (congrArg (Nat.lt l.length) e) (Nat.lt_succ_self l.length)) (fun lt=>Nat.lt_trans (Nat.lt_succ_self _) lt))
    | inr h=>exact ofLex R l r (Nat.succ.inj h.1) ((lexCons R a l r).mp h.2)
  · intro h;cases (shortDef R l r).mp h with
    | inl h=>exact ofLength R (a::l) (a::r) ((cut c (l.length+1) r.length).mpr (by cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with | inl e=>exact Or.inl e | inr h=>exact Or.inr h))
    | inr h=>exact ofLex R (a::l) (a::r) (congrArg Nat.succ h.1) (.cons h.2)

theorem notNil (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) : ¬List.Shortlex R l [] := by
  intro h
  cases (shortDef R l []).mp h with
  | inl h=>exact (fun z=>nomatch z) ((Peanlib.NatRangeExact.mem c 0 l.length).mpr h)
  | inr h=>cases h.2

theorem nilOr (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) : List.Shortlex R [] l∨l=[] := by
  cases l with
  | nil=>exact Or.inr rfl
  | cons a l=>exact Or.inl (ofLength R [] (a::l) ((Peanlib.NatRangeExact.mem c (l.length+1) 0).mp (subsetForward c 1 (l.length+1) (Nat.succ_le_succ (Nat.zero_le _)) (selfSucc c 0))))

theorem singleton (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α) : List.Shortlex R [a] [b]↔R a b := by
  exact (iffLex c R [a] [b] rfl).trans ⟨(fun h=>by cases h with | rel h=>exact h | cons h=>cases h),List.Lex.rel⟩

theorem appendNilLocal {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem appendRight (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r t:List α) (h:List.Shortlex R l r) : List.Shortlex R l (r++t) := by
  cases (shortDef R l r).mp h with
  | inl lt=>
    apply ofLength R l (r++t)
    rw [appendLen];exact (Peanlib.NatRangeExact.mem c _ _).mp (subsetForward c r.length (r.length+t.length) (Nat.le_add_right _ _) ((Peanlib.NatRangeExact.mem c r.length l.length).mpr lt))
  | inr e=>
    cases t with
    | nil=>rw [appendNilLocal];exact h
    | cons a t=>
      apply ofLength R l (r++a::t)
      rw [appendLen,e.1];exact (Peanlib.NatRangeExact.mem c _ _).mp (subsetForward c (r.length+1) (r.length+(a::t).length) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) (selfSucc c r.length))

theorem appendTally {α:Type u} (l r:List α) : (l++r).length=Peanlib.FinCountClean.tally Peanlib.ListUnitShape.unit l.length+r.length := by
  induction l with | nil=>exact (Nat.zero_add _).symm | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendLenPA (c:RangeCert) {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := (appendTally l r).trans (congrArg (fun n=>n+r.length) (Peanlib.ListUnitShape.unitIdentity (sumCert c) l.length))

theorem lexAppendLeft {α:Type u} (R:α→α→Prop) (l r s:List α) (h:List.Lex R l r) : List.Lex R (s++l) (s++r) := by induction s with | nil=>exact h | cons a s ih=>exact .cons ih

theorem appendLeft (c:RangeCert) {α:Type u} (R:α→α→Prop) (l r s:List α) (h:List.Shortlex R l r) : List.Shortlex R (s++l) (s++r) := by
  cases (shortDef R l r).mp h with
  | inl lt=>apply ofLength R;rw [appendLenPA c s l,appendLenPA c s r];exact Nat.add_lt_add_left lt _
  | inr e=>
    apply ofLex R
    · rw [appendLenPA c s l,appendLenPA c s r,e.1]
    · exact lexAppendLeft R l r s e.2

#print axioms prodLexDef
#print axioms appendTally
#print axioms appendLenPA
#print axioms shortDef
#print axioms ofLength
#print axioms ofLex
#print axioms iffLex
#print axioms lexCons
#print axioms shortCons
#print axioms notNil
#print axioms nilOr
#print axioms singleton
#print axioms appendNilLocal
#print axioms appendRight
#print axioms lexAppendLeft
#print axioms appendLeft
end Peanlib.ShortlexExact
