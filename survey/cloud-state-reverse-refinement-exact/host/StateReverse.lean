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
