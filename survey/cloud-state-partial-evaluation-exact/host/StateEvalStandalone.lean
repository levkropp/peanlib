import StateRefinementStandalone
namespace Peanlib.StateReverse
open StateTransition Relation Peanlib.FiniteStateTrajectoryDraft Peanlib.FiniteStateRefinement Peanlib.FunctionIterate
universe u v
private abbrev cert:=Replay.exportedNegative
theorem terminalRun {σ:Type u} {f:σ→Option σ} {a:σ} (h:f a=none) (n:Nat) :
    run f (n+1) a=none := by
  change (tick f)^[n] (f a)=none
  rw [h]
  exact itFixed cert (f:=tick f) (x:=none) rfl n
theorem positiveNoTerminal {σ:Type u} {f:σ→Option σ} {a b:σ}
    (h:f a=none) (p:Reaches₁ f a b) : False := by
  obtain ⟨n,e⟩:=reachPosWitness p
  have bad: (none:Option σ)=some b:=(terminalRun h n).symm.trans e
  nomatch bad
theorem terminalReach {σ:Type u} {f:σ→Option σ} {a b:σ}
    (h:f a=none) (p:Reaches f a b) : b=a := by
  obtain ⟨n,e⟩:=reachWitness p
  cases n with
  | zero=>exact (Option.some.inj e).symm
  | succ n=>
    have bad:(none:Option σ)=some b:=(terminalRun h n).symm.trans e
    nomatch bad
theorem refineReverse {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁:σ₁} {a₂:σ₂}
    (aa:tr a₁ a₂) {b₂:σ₂} (ab:Reaches f₂ a₂ b₂) :
    ∃ c₁ c₂,Reaches f₂ b₂ c₂∧tr c₁ c₂∧Reaches f₁ a₁ c₁ := by
  induction ab with
  | refl=>exact ⟨a₁,a₂,.refl,aa,.refl⟩
  | @tail d e _ de ih =>
    obtain ⟨c₁,c₂,dc,hc,ac⟩:=ih
    obtain ⟨n,runC⟩:=reachWitness dc
    cases n with
    | zero =>
      have eq:d=c₂:=Option.some.inj runC
      subst c₂
      have h:=H hc
      cases v:f₁ c₁ with
      | none=>rw [v] at h
              have bad:=de.symm.trans h
              nomatch bad
      | some b =>
        rw [v] at h
        obtain ⟨g,hg,pg⟩:=h
        exact ⟨b,g,reachesForward pg de,hg,.tail ac v⟩
    | succ n =>
      exact ⟨c₁,c₂,reachesForward (witnessReachPos runC) de,hc,ac⟩
end Peanlib.StateReverse
namespace Peanlib.StateEval
open StateTransition Relation Peanlib.FiniteStateTrajectoryDraft Peanlib.FiniteStateRefinement Peanlib.StateReverse Peanlib.FunctionIterate
universe u v
private abbrev cert:=Replay.exportedNegative
def stepP {σ:Type u} (f:σ→Option σ) (a:σ) : Part (σ⊕σ) :=
  Part.some ((f a).elim (Sum.inl a) Sum.inr)
abbrev stepRel {σ:Type u} (f:σ→Option σ) (x y:σ) : Prop := Sum.inr x∈stepP f y
theorem inrStep {σ:Type u} {f:σ→Option σ} {x y:σ} (h:stepRel f x y) : f y=some x := by
  have e:Sum.inr x=(f y).elim (Sum.inl y) Sum.inr:=Part.mem_some_iff.mp h
  cases q:f y with
  | none=>rw [q] at e;nomatch e
  | some b=>rw [q] at e;exact congrArg some (Sum.inr.inj e).symm
theorem stepInr {σ:Type u} {f:σ→Option σ} {x y:σ} (h:f y=some x) : stepRel f x y := by
  change Sum.inr x∈Part.some ((f y).elim (Sum.inl y) Sum.inr)
  rw [h];exact Part.mem_some _
theorem stopEval {σ:Type u} {f:σ→Option σ} {a:σ} (h:f a=none) : a∈eval f a := by
  change a∈PFun.fix (stepP f) a
  unfold PFun.fix
  apply Part.mem_assert (show Acc (stepRel f) a from ⟨a,fun b hb=>by have e:=inrStep hb;rw [h] at e;nomatch e⟩)
  rw [WellFounded.fixF_eq]
  apply Part.mem_assert True.intro
  split
  next b e =>
    have e' : (f a).elim (Sum.inl a) Sum.inr = Sum.inl b := e
    rw [h] at e'
    exact Part.mem_some_iff.mpr (Sum.inl.inj e')
  next b e =>
    have e' : (f a).elim (Sum.inl a) Sum.inr = Sum.inr b := e
    rw [h] at e'
    nomatch e'
theorem evalAcc {σ:Type u} {f:σ→Option σ} {a c:σ} (h:c∈eval f a) : Acc (stepRel f) a := by
  change c∈PFun.fix (stepP f) a at h
  unfold PFun.fix at h
  exact (Part.mem_assert_iff.mp h).1
theorem pushEval {σ:Type u} {f:σ→Option σ} {a b c:σ} (h:f a=some b) (hc:c∈eval f b) : c∈eval f a := by
  change c∈PFun.fix (stepP f) b at hc
  unfold PFun.fix at hc
  obtain ⟨acc,hm⟩:=Part.mem_assert_iff.mp hc
  change c∈PFun.fix (stepP f) a
  unfold PFun.fix
  apply Part.mem_assert (show Acc (stepRel f) a from ⟨a,fun t ht=>
    have e:b=t:=Option.some.inj (h.symm.trans (inrStep ht))
    e ▸ acc⟩)
  rw [WellFounded.fixF_eq]
  apply Part.mem_assert True.intro
  split
  next r e=>
    have e':(f a).elim (Sum.inl a) Sum.inr=Sum.inl r:=e
    rw [h] at e'
    nomatch e'
  next t e=>
    have e':(f a).elim (Sum.inl a) Sum.inr=Sum.inr t:=e
    rw [h] at e'
    have eq:b=t:=Sum.inr.inj e'
    subst t
    exact hm
theorem pullEval {σ:Type u} {f:σ→Option σ} {a b c:σ} (h:f a=some b) (hc:c∈eval f a) : c∈eval f b := by
  change c∈PFun.fix (stepP f) a at hc
  unfold PFun.fix at hc
  obtain ⟨acc,hm⟩:=Part.mem_assert_iff.mp hc
  rw [WellFounded.fixF_eq] at hm
  obtain ⟨hd,hr⟩:=Part.mem_assert_iff.mp hm
  split at hr
  next r e=>
    have e':(f a).elim (Sum.inl a) Sum.inr=Sum.inl r:=e
    rw [h] at e'
    nomatch e'
  next t e=>
    have e':(f a).elim (Sum.inl a) Sum.inr=Sum.inr t:=e
    rw [h] at e'
    have eq:b=t:=Sum.inr.inj e'
    subst t
    change c∈PFun.fix (stepP f) b
    unfold PFun.fix
    exact Part.mem_assert (acc.inv (stepInr h)) hr
theorem stopUnique {σ:Type u} {f:σ→Option σ} {a b:σ} (h:f a=none) (hb:b∈eval f a) : b=a :=
  Part.mem_unique hb (stopEval h)
theorem evalToReach {σ:Type u} {f:σ→Option σ} {a b:σ} (h:b∈eval f a) :
    Reaches f a b ∧ f b=none := by
  have acc:=evalAcc h
  induction acc with
  | intro a ha ih =>
    cases eq:f a with
    | none =>
      have e:=stopUnique eq h
      exact ⟨e.symm ▸ .refl,e.symm ▸ eq⟩
    | some c =>
      obtain ⟨r,g⟩:=ih c (stepInr eq) (pullEval eq h)
      have p:Reaches f a c:=witnessReach (n:=1) eq
      exact ⟨joinRun p r,g⟩
theorem evalOfRun {σ:Type u} {f:σ→Option σ} {a b:σ} (h:f b=none) (n:Nat)
    (r:run f n a=some b) : b∈eval f a := by
  induction n generalizing a with
  | zero =>
    have e:a=b:=Option.some.inj r
    exact e.symm ▸ stopEval h
  | succ n ih =>
    cases q:f a with
    | none=>exact False.elim (by have e: (none:Option σ)=some b:=(terminalRun q n).symm.trans r;nomatch e)
    | some c =>
      have suf:run f n c=some b:=by
        change (tick f)^[n] (f a)=some b at r
        rw [q] at r;exact r
      exact pushEval q (ih suf)
theorem evalIff {σ:Type u} {f:σ→Option σ} {a b:σ} : b∈eval f a↔Reaches f a b∧f b=none :=
  ⟨evalToReach,fun ⟨p,h⟩=>let ⟨n,r⟩:=reachWitness p;evalOfRun h n r⟩
theorem evalMaxPos {σ:Type u} {f:σ→Option σ} {a b:σ} (h:b∈eval f a) (c:σ) : ¬Reaches₁ f b c :=
  positiveNoTerminal (evalIff.mp h).2
theorem evalMax {σ:Type u} {f:σ→Option σ} {a b:σ} (h:b∈eval f a) {c:σ} :
    Reaches f b c↔c=b :=
  ⟨terminalReach (evalIff.mp h).2,fun e=>e.symm ▸ .refl⟩
theorem simEval {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁ b₁:σ₁} {a₂:σ₂}
    (aa:tr a₁ a₂) (ab:b₁∈eval f₁ a₁) : ∃ b₂,tr b₁ b₂∧b₂∈eval f₂ a₂ := by
  obtain ⟨p,h⟩:=evalIff.mp ab
  obtain ⟨b₂,hb,q⟩:=refineReach H aa p
  have hh:=H hb
  rw [h] at hh
  exact ⟨b₂,hb,evalIff.mpr ⟨q,hh⟩⟩
theorem simEvalRev {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁:σ₁} {b₂ a₂:σ₂}
    (aa:tr a₁ a₂) (ab:b₂∈eval f₂ a₂) : ∃ b₁,tr b₁ b₂∧b₁∈eval f₁ a₁ := by
  obtain ⟨p,h⟩:=evalIff.mp ab
  obtain ⟨b₁,c₂,q,hb,r⟩:=refineReverse H aa p
  have e:c₂=b₂:=terminalReach h q
  subst c₂
  refine ⟨b₁,hb,evalIff.mpr ⟨r,?_⟩⟩
  have hh:=H hb
  cases eq:f₁ b₁ with
  | none=>rfl
  | some c =>
    rw [eq] at hh
    obtain ⟨d,_,p⟩:=hh
    exact False.elim (positiveNoTerminal h p)
theorem simDom {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁:σ₁} {a₂:σ₂} (aa:tr a₁ a₂) :
    (eval f₂ a₂).Dom↔(eval f₁ a₁).Dom :=
  ⟨fun h=>let ⟨_,_,h',_⟩:=simEvalRev H aa ⟨h,rfl⟩;h',
   fun h=>let ⟨_,_,h',_⟩:=simEval H aa ⟨h,rfl⟩;h'⟩
end Peanlib.StateEval
