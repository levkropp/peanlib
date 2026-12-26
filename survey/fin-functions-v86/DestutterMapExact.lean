import DestutterExact
namespace Peanlib.DestutterMapExact
open Peanlib.NatRangeExact Peanlib.DestutterExact
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
theorem firstTwo (c:RangeCert) {α:Type u} (a b:α) (l:List α) : a∈a::b::l ∧ b∈a::b::l := by
  have ha : 0<(a::b::l).length := (cut c 0 (l.length+1)).mpr (Or.inr (Nat.succ_pos _))
  have hb : 1<(a::b::l).length := (cut c 1 (l.length+1)).mpr (Nat.eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le _)))
  exact ⟨getMem (a::b::l) ⟨0,ha⟩,getMem (a::b::l) ⟨1,hb⟩⟩
theorem tailMem {α:Type u} {a x:α} {l:List α} (h:x∈l) : x∈a::l := .tail _ h
theorem skipMem {α:Type u} {a b x:α} {l:List α} (h:x∈a::l) : x∈a::b::l := by cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (.tail _ h)
theorem mapGreedy (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) [DecidableRel R] (S:β→β→Prop) [DecidableRel S]
    (f:α→β) (a:α) (l:List α)
    (h:∀ x∈a::l,∀ y∈a::l,R x y↔S (f x) (f y)) : (l.destutter' R a).map f=(l.map f).destutter' S (f a) := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    have marks:=firstTwo c a b l
    have hab:=h a marks.1 b marks.2
    by_cases hr:R a b
    · have hs:=hab.mp hr
      rw [List.destutter',if_pos hr]
      change f a::(l.destutter' R b).map f = List.destutter' S (f a) (f b::l.map f)
      rw [List.destutter',if_pos hs]
      exact congrArg (List.cons (f a)) (ih b (fun x hx y hy=>h x (.tail _ hx) y (.tail _ hy)))
    · have hs:¬S (f a) (f b):=fun hy=>hr (hab.mpr hy)
      rw [List.destutter',if_neg hr]
      change (l.destutter' R a).map f = List.destutter' S (f a) (f b::l.map f)
      rw [List.destutter',if_neg hs]
      exact ih a (fun x hx y hy=>h x (skipMem hx) y (skipMem hy))
theorem mapAll (c:RangeCert) {α:Type u} {β:Type v} (R:α→α→Prop) [DecidableRel R] (S:β→β→Prop) [DecidableRel S]
    (f:α→β) (l:List α) (h:∀ x∈l,∀ y∈l,R x y↔S (f x) (f y)) : (l.destutter R).map f=(l.map f).destutter S := by
  cases l with | nil=>rfl | cons a l=>exact mapGreedy c R S f a l h
theorem mapNe (c:RangeCert) {α:Type u} {β:Type v} [DecidableEq α] [DecidableEq β] (f:α→β) (l:List α) (hf:Function.Injective f) :
    (l.destutter (·≠·)).map f=(l.map f).destutter (·≠·) := mapAll c _ _ f l (fun x _ y _=>⟨fun h e=>h (hf e),fun h e=>h (congrArg f e)⟩)
def memDec {α:Type u} [DecidableEq α] (a:α) : (l:List α)→Decidable (a∈l)
  | [] => isFalse (fun h=>nomatch h)
  | b::l => if h:a=b then isTrue (h ▸ List.Mem.head l) else match memDec a l with
    | isTrue p=>isTrue (.tail _ p)
    | isFalse p=>isFalse (fun q=>by cases q with | head=>exact h rfl | tail _ q=>exact p q)
theorem dedupStep {α:Type u} [DecidableEq α] (a:α) (l:List α) : (a::l).dedup=@ite (List α) (a∈l.dedup) (memDec a l.dedup) l.dedup (a::l.dedup) := by
  letI := memDec a l.dedup
  change (if ∀ b∈l.dedup,a≠b then a::l.dedup else l.dedup)=_
  by_cases hm:a∈l.dedup
  · have hn:¬∀ b∈l.dedup,a≠b := fun h=>h a hm rfl
    rw [if_neg hn,if_pos hm]
  · have hp:∀ b∈l.dedup,a≠b := fun b hb eb=>hm (eb.symm ▸ hb)
    rw [if_pos hp,if_neg hm]
theorem dedupMem {α:Type u} [DecidableEq α] (a:α) (l:List α) : a∈l.dedup↔a∈l := by
  induction l generalizing a with
  | nil=>exact Iff.rfl
  | cons b l ih=>
    rw [dedupStep]
    letI := memDec b l.dedup
    by_cases h:b∈l.dedup
    · rw [if_pos h]
      exact ⟨fun e=>.tail _ ((ih a).mp e),fun e=>by cases e with | head=>exact h | tail _ e=>exact (ih a).mpr e⟩
    · rw [if_neg h]
      exact ⟨fun e=>by cases e with | head=>exact .head _ | tail _ e=>exact .tail _ ((ih a).mp e),fun e=>by cases e with | head=>exact .head _ | tail _ e=>exact .tail _ ((ih a).mpr e)⟩
theorem pairwiseDedup (c:RangeCert) {α:Type u} [DecidableEq α] (R:α→α→Prop) [Std.Antisymm R] (l:List α) (h:l.Pairwise R) :
    l.destutter (·≠·)=l.dedup := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rw [dedupStep];exact (if_neg (fun h=>nomatch h)).symm
    | cons b l=>
      cases h with
      | cons h ht=>
        have e:=ih ht
        letI := memDec a (b::l).dedup
        rw [dedupStep]
        change (if a≠b then a::l.destutter' (·≠·) b else l.destutter' (·≠·) a)=_
        by_cases hab:a=b
        · have hm:b∈(b::l).dedup:=Eq.mp (congrArg (fun xs:List α=>b∈xs) e) (memHead c (·≠·) l b)
          have hm':a∈(b::l).dedup:=hab.symm ▸ hm
          rw [if_pos hm',if_neg (fun q=>q hab)]
          subst a
          exact e
        · have hm:¬a∈b::l:=fun hx=>by
            cases hx with
            | head=>exact hab rfl
            | tail _ ha=>
              cases ht with
              | cons ht _ =>
                exact hab (antisymm (h b (.head _)) (ht a ha))
          have hd:¬a∈(b::l).dedup:=fun hx=>hm ((dedupMem a _).mp hx)
          rw [if_neg hd,if_pos hab]
          exact congrArg (List.cons a) e
end Peanlib.DestutterMapExact
#print axioms Peanlib.DestutterMapExact.firstTwo
#print axioms Peanlib.DestutterMapExact.mapGreedy
#print axioms Peanlib.DestutterMapExact.mapAll
#print axioms Peanlib.DestutterMapExact.mapNe

#print axioms Peanlib.DestutterMapExact.pairwiseDedup
