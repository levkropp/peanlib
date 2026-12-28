import CastMapPrimePort
import Mathlib.Computability.RegularExpressions
namespace Peanlib.RegexFiniteDraft
open RegularExpression
universe u
private theorem propagate (P:Nat→Prop) (z:P 0) (s:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n
theorem zeroRead {α:Type u} [DecidableEq α] (l:List α) :
    (0:RegularExpression α).rmatch l=false := by
  refine propagate (fun n=>∀ l:List α,l.length=n→(0:RegularExpression α).rmatch l=false) ?_ ?_ l.length l rfl
  · intro l h;cases l with
    | nil=>rfl
    | cons a l=>nomatch h
  · intro n ih l h;cases l with
    | nil=>nomatch h
    | cons a l=>exact ih l (Nat.succ.inj h)
theorem oneRead {α:Type u} [DecidableEq α] (l:List α) :
    (1:RegularExpression α).rmatch l ↔ l=[] := by
  cases l with
  | nil=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons a l=>
    constructor
    · intro h;change (0:RegularExpression α).rmatch l=true at h
      exact False.elim (Bool.noConfusion ((zeroRead l).symm.trans h))
    · intro h;nomatch h
theorem charRead {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    (RegularExpression.char a).rmatch l ↔ l=[a] := by
  cases l with
  | nil=>
    constructor
    · intro h;change false=true at h;nomatch h
    · intro h;nomatch h
  | cons b l =>
    change (if a=b then (1:RegularExpression α) else 0).rmatch l=true ↔ b::l=[a]
    by_cases h:a=b
    · subst b;rw [if_pos rfl]
      exact (oneRead l).trans ⟨congrArg (List.cons a),fun e=>(List.cons.inj e).2⟩
    · rw [if_neg h,zeroRead]
      constructor
      · intro e;nomatch e
      · intro e;exact False.elim (h (List.cons.inj e).1.symm)
theorem orTrueCF (a b:Bool) : (a||b)=true↔a=true∨b=true := by
  cases a <;> cases b
  · exact ⟨fun h=>Bool.noConfusion h,fun h=>h.elim Bool.noConfusion Bool.noConfusion⟩
  · exact ⟨fun _=>Or.inr rfl,fun _=>rfl⟩
  · exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  · exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
theorem andTrueCF (a b:Bool) : (a&&b)=true↔a=true∧b=true := by
  cases a <;> cases b
  · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.1⟩
  · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.1⟩
  · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.2⟩
  · exact ⟨fun _=>⟨rfl,rfl⟩,fun _=>rfl⟩
theorem addRead {α:Type u} [DecidableEq α] (P Q:RegularExpression α) (l:List α) :
    (P+Q).rmatch l ↔ P.rmatch l∨Q.rmatch l := by
  refine propagate (fun n=>∀ (P Q:RegularExpression α) (l:List α),l.length=n→
    ((P+Q).rmatch l↔P.rmatch l∨Q.rmatch l)) ?_ ?_ l.length P Q l rfl
  · intro P Q l h;cases l with
    | nil=>change (P.matchEpsilon||Q.matchEpsilon)=true↔P.matchEpsilon=true∨Q.matchEpsilon=true
           exact orTrueCF _ _
    | cons a l=>nomatch h
  · intro n ih P Q l h;cases l with
    | nil=>nomatch h
    | cons a l=>exact ih (P.deriv a) (Q.deriv a) l (Nat.succ.inj h)
theorem emptyAppend {α:Type u} (x y:List α) (h:[] = x++y) : x=[] ∧ y=[] := by
  cases x with
  | nil=>exact ⟨rfl,h.symm⟩
  | cons a x=>nomatch h
theorem mulRead {α:Type u} [DecidableEq α] (P Q:RegularExpression α) (l:List α) :
    (P*Q).rmatch l ↔ ∃ x y : List α, l=x++y ∧ P.rmatch x ∧ Q.rmatch y := by
  refine propagate (fun n=>∀ (P Q:RegularExpression α) (l:List α),l.length=n→
    ((P*Q).rmatch l↔∃ x y:List α,l=x++y∧P.rmatch x∧Q.rmatch y)) ?_ ?_ l.length P Q l rfl
  · intro P Q l h
    cases l with
    | cons a l=>nomatch h
    | nil =>
      change (P.matchEpsilon&&Q.matchEpsilon)=true ↔ _
      constructor
      · intro h;have e:=(andTrueCF _ _).mp h
        exact ⟨[],[],rfl,e.1,e.2⟩
      · intro ⟨x,y,h,hx,hy⟩
        obtain ⟨ex,ey⟩:=emptyAppend x y h
        subst x;subst y
        exact (andTrueCF _ _).mpr ⟨hx,hy⟩
  · intro n ih P Q l h
    cases l with
    | nil=>nomatch h
    | cons a l =>
      have le:l.length=n:=Nat.succ.inj h
      have cut:=ih (P.deriv a) Q l le
      change (if P.matchEpsilon then P.deriv a*Q+Q.deriv a else P.deriv a*Q).rmatch l=true ↔ _
      by_cases hp:P.matchEpsilon=true
      · rw [if_pos hp]
        constructor
        · intro h
          cases (addRead _ _ l).mp h with
          | inl h=>obtain ⟨x,y,e,hx,hy⟩:=cut.mp h;exact ⟨a::x,y,congrArg (List.cons a) e,hx,hy⟩
          | inr h=>exact ⟨[],a::l,rfl,hp,h⟩
        · intro ⟨x,y,e,hx,hy⟩
          apply (addRead _ _ l).mpr
          cases x with
          | nil=>
            change a::l=y at e
            exact Or.inr (Eq.mpr (congrArg (fun v=>Q.rmatch v=true) e) hy)
          | cons b x=>
            obtain ⟨ab,el⟩:=List.cons.inj e
            subst b
            exact Or.inl (cut.mpr ⟨x,y,el,hx,hy⟩)
      · rw [if_neg hp]
        constructor
        · intro h;obtain ⟨x,y,e,hx,hy⟩:=cut.mp h
          exact ⟨a::x,y,congrArg (List.cons a) e,hx,hy⟩
        · intro ⟨x,y,e,hx,hy⟩
          cases x with
          | nil=>exact False.elim (hp hx)
          | cons b x=>
            obtain ⟨ab,el⟩:=List.cons.inj e
            subst b
            exact cut.mpr ⟨x,y,el,hx,hy⟩
end Peanlib.RegexFiniteDraft
namespace Peanlib.RegexStarDraft
open RegularExpression Peanlib.RegexFiniteDraft
universe u
private theorem propagate (P:Nat→Prop) (z:P 0) (s:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n
theorem appendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem starRead {α:Type u} [DecidableEq α] (P:RegularExpression α) : ∀ x:List α,
    (star P).rmatch x ↔ ∃ S:List (List α),x=S.flatten∧∀ t∈S,t≠[]∧P.rmatch t := by
  intro x
  refine propagate (fun n=>∀ x:List α,x.length≤n→((star P).rmatch x ↔
      ∃ S:List (List α),x=S.flatten∧∀ t∈S,t≠[]∧P.rmatch t)) ?_ ?_ x.length x (Nat.le_refl _)
  · intro x h
    cases x with
    | cons a l=>exact False.elim (Nat.not_succ_le_zero _ h)
    | nil=>exact ⟨fun _=>⟨[],rfl,fun _ h=>by cases h⟩,fun _=>rfl⟩
  · intro n ih x hn
    cases x with
    | nil=>exact ⟨fun _=>⟨[],rfl,fun _ h=>by cases h⟩,fun _=>rfl⟩
    | cons a x =>
      have le:x.length≤n:=Nat.le_of_succ_le_succ hn
      change (P.deriv a * star P).rmatch x=true ↔ _
      constructor
      · intro h
        obtain ⟨l,r,e,hl,hr⟩:=(mulRead (P.deriv a) (star P) x).mp h
        have rb:r.length≤n:=Nat.le_trans
          (Eq.mpr (congrArg (fun k=>r.length≤k) (congrArg List.length e)) (appendLen l r ▸ Nat.le_add_left r.length l.length)) le
        obtain ⟨S,es,hs⟩:=(ih r rb).mp hr
        refine ⟨(a::l)::S,congrArg (List.cons a) (e.trans (congrArg (List.append l) es)),?_⟩
        intro t ht;cases ht with
        | head=>
          constructor
          · intro e;nomatch e
          · exact hl
        | tail _ hm=>exact hs t hm
      · intro ⟨S,e,he⟩
        cases S with
        | nil=>nomatch e
        | cons l S =>
          have hl:=he l (List.Mem.head _)
          cases l with
          | nil=>exact False.elim (hl.1 rfl)
          | cons b l =>
            change a::x=b::(l++S.flatten) at e
            obtain ⟨ab,ex⟩:=List.cons.inj e
            subst b
            have rb:S.flatten.length≤n:=Nat.le_trans
              (Eq.mpr (congrArg (fun k=>S.flatten.length≤k) (congrArg List.length ex))
                (appendLen l S.flatten ▸ Nat.le_add_left S.flatten.length l.length)) le
            exact (mulRead (P.deriv a) (star P) x).mpr
              ⟨l,S.flatten,ex,hl.2,(ih S.flatten rb).mpr ⟨S,rfl,fun t ht=>he t (List.Mem.tail _ ht)⟩⟩
end Peanlib.RegexStarDraft
namespace Peanlib.RegexLanguageDraft
open RegularExpression Peanlib.RegexFiniteDraft Peanlib.RegexStarDraft
open scoped Computability
universe u
private theorem propagate (P:Nat→Prop) (z:P 0) (s:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n
theorem prune {α:Type u} (L:Language α) (S:List (List α)) (h:∀ y∈S,y∈L) :
    ∃ T:List (List α), S.flatten=T.flatten∧∀ y∈T,y∈L∧y≠[] := by
  refine propagate (fun n=>∀ S:List (List α),S.length=n→(∀ y∈S,y∈L)→
    ∃ T:List (List α),S.flatten=T.flatten∧∀ y∈T,y∈L∧y≠[]) ?_ ?_ S.length S rfl h
  · intro S e h;cases S with
    | nil=>exact ⟨[],rfl,fun _ h=>by cases h⟩
    | cons a S=>nomatch e
  · intro n ih S e h;cases S with
    | nil=>nomatch e
    | cons a S =>
      obtain ⟨T,et,ht⟩:=ih S (Nat.succ.inj e) (fun y hy=>h y (List.Mem.tail _ hy))
      cases a with
      | nil=>exact ⟨T,et,ht⟩
      | cons a l=>
        refine ⟨(a::l)::T,congrArg (List.append (a::l)) et,?_⟩
        intro y hy;cases hy with
        | head=>constructor
                · exact h _ (List.Mem.head _)
                · intro e;nomatch e
        | tail _ hm=>exact ht _ hm
theorem starNonempty {α:Type u} {L:Language α} {x:List α} :
    x∈L∗ ↔ ∃ S:List (List α),x=S.flatten∧∀ y∈S,y∈L∧y≠[] := by
  constructor
  · intro ⟨S,e,h⟩;obtain ⟨T,et,ht⟩:=prune L S h;exact ⟨T,e.trans et,ht⟩
  · intro ⟨S,e,h⟩;exact ⟨S,e,fun y hy=>(h y hy).1⟩
theorem recognized {α:Type u} [DecidableEq α] (P:RegularExpression α) (x:List α) :
    P.rmatch x ↔ x∈P.matches' := by
  induction P generalizing x with
  | zero =>constructor
           · intro h;exact Bool.noConfusion ((zeroRead x).symm.trans h)
           · intro h;exact False.elim h
  | epsilon=>exact oneRead x
  | char a=>exact charRead a x
  | plus P Q ihP ihQ =>
    exact (addRead P Q x).trans ⟨fun h=>h.elim (fun e=>Or.inl ((ihP _).mp e)) (fun e=>Or.inr ((ihQ _).mp e)),
      fun h=>h.elim (fun e=>Or.inl ((ihP _).mpr e)) (fun e=>Or.inr ((ihQ _).mpr e))⟩
  | comp P Q ihP ihQ =>
    constructor
    · intro h
      obtain ⟨l,r,e,hl,hr⟩:=(mulRead P Q x).mp h
      exact ⟨l,(ihP _).mp hl,r,(ihQ _).mp hr,e.symm⟩
    · intro ⟨l,hl,r,hr,e⟩
      exact (mulRead P Q x).mpr ⟨l,r,e.symm,(ihP _).mpr hl,(ihQ _).mpr hr⟩
  | star P ih =>
    constructor
    · intro h
      obtain ⟨S,e,hs⟩:=(starRead P x).mp h
      exact ⟨S,e,fun t ht=>(ih _).mp (hs t ht).2⟩
    · intro h
      obtain ⟨S,e,hs⟩:=starNonempty.mp h
      exact (starRead P x).mpr ⟨S,e,fun t ht=>⟨(hs t ht).2,(ih _).mpr (hs t ht).1⟩⟩
end Peanlib.RegexLanguageDraft
