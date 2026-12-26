namespace Peanlib.CFGRewrite
open Peanlib.ScopeListSum
universe u v
abbrev Comp := ∀ n i:Nat, NLt i n→NEx fun j=>i+j+1=n
abbrev RevCert := NPair Cert Comp

theorem splitCert (c:RevCert) : Cert := by
  intro p q i h no deny
  apply c
  intro split _
  exact split p q i h no deny

theorem compPA (c:RevCert) (n i:Nat) (h:i<n) : i+(n-(i+1))+1=n := by
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rev
  apply rev n i ((nLtIff _ _).mpr h)
  intro j eq
  have e:(i+1)+j=n:=(Nat.add_right_comm i 1 j).trans eq
  have e':n-(i+1)=j:=(congrArg (fun z=> z-(i+1)) e).symm.trans (addSubCancelLeft (i+1) j)
  exact deny (e' ▸ eq)

theorem revAux {α:Type u} (l r t:List α) : l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>exact ih (a::r)

theorem revCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] :=
  revAux l [] [a]

theorem revAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm

theorem revLen {α:Type u} (l:List α) : l.reverse.length=l.length := revAuxLen l []

theorem revRead {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : readOpt l.reverse i=readOpt l j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [revCons,h,←revLen l]
      exact appendRight l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(revLen l).symm ▸ hi
      rw [revCons,appendLeft _ _ _ hr]
      exact ih i j h

theorem revAppend {α:Type u} (a b:List α) : (a++b).reverse=b.reverse++a.reverse := by
  induction a with
  | nil=>exact (appendNil _).symm
  | cons x a ih=>
    change (x::(a++b)).reverse=b.reverse++(x::a).reverse
    rw [revCons,ih,revCons,appendAssoc]

theorem reverseInvPA (c:RevCert) {α:Type u} (l:List α) : l.reverse.reverse=l := by
  have hl:l.reverse.reverse.length=l.length:=(revLen _).trans (revLen _)
  apply extLen _ _ hl
  intro i hi
  have h:i<l.length:=hl ▸ hi
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=compPA c _ _ h
  exact (revRead l.reverse i j (e.trans (revLen l).symm)).trans (revRead l j i ((congrArg (·+1) (Nat.add_comm j i)).trans e))

theorem ruleRevInvPA (c:RevCert) {T:Type u} {N:Type v} (r:ContextFreeRule T N) : r.reverse.reverse=r := by
  cases r with
  | mk a l=>exact congrArg (ContextFreeRule.mk a) (reverseInvPA c l)

theorem ruleRevInjPA (c:RevCert) {T:Type u} {N:Type v} : Function.Injective (ContextFreeRule.reverse : ContextFreeRule T N→ContextFreeRule T N) := by
  intro a b h
  exact (ruleRevInvPA c a).symm.trans ((congrArg ContextFreeRule.reverse h).trans (ruleRevInvPA c b))

theorem ruleRevSurjPA (c:RevCert) {T:Type u} {N:Type v} : Function.Surjective (ContextFreeRule.reverse : ContextFreeRule T N→ContextFreeRule T N) :=
  fun r=>⟨r.reverse,ruleRevInvPA c r⟩

theorem rewriteReversePA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : r.reverse.Rewrites l.reverse s.reverse := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA (splitCert c) h
  rw [revAppend,revAppend,revAppend,revAppend,←appendAssoc,←appendAssoc]
  exact fromParts r.reverse b.reverse a.reverse

theorem rewriteReverseIffPA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} : r.reverse.Rewrites l.reverse s.reverse ↔ r.Rewrites l s := by
  constructor
  · intro h
    have he:=rewriteReversePA c h
    rw [ruleRevInvPA c,reverseInvPA c,reverseInvPA c] at he
    exact he
  · exact rewriteReversePA c

theorem rewriteReverseCommPA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} : r.reverse.Rewrites l s ↔ r.Rewrites l.reverse s.reverse := by
  have e:=rewriteReverseIffPA c (r:=r.reverse) (l:=l) (s:=s)
  rw [ruleRevInvPA c] at e
  exact e.symm
end Peanlib.CFGRewrite
