-- Source-only, NOT checked. Immutable function-iterate-arithmetic receipt.
import GroupedPort
import Mathlib.Computability.StateTransition
namespace Peanlib.FiniteStateTrajectoryDraft
open Relation StateTransition Peanlib.FunctionIterate
universe u v
private abbrev cert:=Replay.exportedNegative
def tick {σ : Type u} (f : σ → Option σ) (o : Option σ) : Option σ := o.bind f
def run {σ : Type u} (f : σ → Option σ) (n : Nat) (a : σ) : Option σ :=
  (tick f)^[n] (some a)
theorem runSucc {σ:Type u} (f:σ→Option σ) (n:Nat) (a:σ) :
    run f n.succ a=(run f n a).bind f :=
  itRightApply cert (tick f) n (some a)
theorem runAdd {σ:Type u} {f:σ→Option σ} {m n:Nat} {a b:σ}
    (h:run f m a=some b) : run f (n+m) a=run f n b :=
  (itAddApply cert (tick f) n m (some a)).trans (congrArg ((tick f)^[n]) h)
theorem reachWitness {σ:Type u} {f:σ→Option σ} {a b:σ} (h:Reaches f a b) :
    ∃ n:Nat,run f n a=some b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n,hn⟩:=ih
    exact ⟨n+1,(runSucc f n a).trans (by rw [hn];exact hstep)⟩
theorem witnessReach {σ:Type u} {f:σ→Option σ} {a b:σ} {n:Nat}
    (h:run f n a=some b) : Reaches f a b := by
  induction n generalizing b with
  | zero => have e: a=b:=Option.some.inj h;cases e;exact .refl
  | succ n ih =>
    rw [runSucc] at h
    cases r:run f n a with
    | none=>rw [r] at h;nomatch h
    | some c=>rw [r] at h
              exact .tail (ih r) h
theorem reachPosWitness {σ:Type u} {f:σ→Option σ} {a b:σ} (h:Reaches₁ f a b) :
    ∃ n:Nat,run f (n+1) a=some b := by
  induction h with
  | single h=>exact ⟨0,h⟩
  | tail _ hs ih=>obtain ⟨n,hn⟩:=ih;exact ⟨n+1,(runSucc f (n+1) a).trans (by rw [hn];exact hs)⟩
theorem witnessReachPos {σ:Type u} {f:σ→Option σ} {a b:σ} {n:Nat}
    (h:run f (n+1) a=some b) : Reaches₁ f a b := by
  induction n generalizing b with
  | zero=>exact .single h
  | succ n ih=>
    rw [runSucc] at h
    cases q:run f (n+1) a with
    | none=>rw [q] at h;nomatch h
    | some c=>rw [q] at h;exact .tail (ih q) h
-- Actual arithmetic finite gap is extracted and checked PA iterate addition
-- turns the original trajectory into its suffix.
theorem reachesTotal {σ:Type u} {f:σ→Option σ} {a b d:σ}
    (hb:Reaches f a b) (hd:Reaches f a d) :
    Reaches f b d ∨ Reaches f d b := by
  obtain ⟨m,hm⟩:=reachWitness hb
  obtain ⟨n,hn⟩:=reachWitness hd
  cases Nat.le_total m n with
  | inl h =>
    obtain ⟨k,e⟩:=Nat.le.dest h
    have e':k+m=n:=(addComm cert k m).trans e
    have r:run f (k+m) a=some d:=e'.symm ▸ hn
    exact Or.inl (witnessReach ((runAdd (n:=k) hm).symm.trans r))
  | inr h =>
    obtain ⟨k,e⟩:=Nat.le.dest h
    have e':k+n=m:=(addComm cert k n).trans e
    have r:run f (k+n) a=some b:=e'.symm ▸ hm
    exact Or.inr (witnessReach ((runAdd (n:=k) hn).symm.trans r))
theorem reachesEqFirst {σ:Type u} {f:σ→Option σ} {a b d:σ} (h:f a=f b) :
    Reaches₁ f a d ↔ Reaches₁ f b d := by
  constructor <;> intro g
  · obtain ⟨n,e⟩:=reachPosWitness g
    apply witnessReachPos (n:=n)
    change (tick f)^[n] (f b)=some d
    rw [←h]
    exact e
  · obtain ⟨n,e⟩:=reachPosWitness g
    apply witnessReachPos (n:=n)
    change (tick f)^[n] (f a)=some d
    rw [h]
    exact e
theorem reachesForward {σ:Type u} {f:σ→Option σ} {a b d:σ}
    (g:Reaches₁ f a d) (h:b∈f a) : Reaches f b d := by
  obtain ⟨n,e⟩:=reachPosWitness g
  apply witnessReach (n:=n)
  change (tick f)^[n] (f a)=some d at e
  change f a=some b at h
  rw [h] at e
  exact e
-- Remaining refinement tr_reaches₁/tr_reaches/tr_reaches_rev: actual finite
-- length witness induction, assemble positive length sums; no logical alias credit.
end Peanlib.FiniteStateTrajectoryDraft
namespace Peanlib.FiniteStateRefinement
open StateTransition Relation Peanlib.FiniteStateTrajectoryDraft Peanlib.FunctionIterate
universe u v
private abbrev cert:=Replay.exportedNegative
theorem joinRun {σ:Type u} {f:σ→Option σ} {a b d:σ}
    (h:Reaches f a b) (g:Reaches f b d) : Reaches f a d := by
  obtain ⟨m,hm⟩:=reachWitness h
  obtain ⟨n,hn⟩:=reachWitness g
  exact witnessReach ((runAdd (n:=n) hm).trans hn)
theorem joinPos {σ:Type u} {f:σ→Option σ} {a b d:σ}
    (h:Reaches₁ f a b) (g:Reaches₁ f b d) : Reaches₁ f a d := by
  obtain ⟨m,hm⟩:=reachPosWitness h
  obtain ⟨n,hn⟩:=reachPosWitness g
  have e:= (runAdd (n:=n+1) hm).trans hn
  exact witnessReachPos (n:=n+1+m) e
theorem leftJoinPos {σ:Type u} {f:σ→Option σ} {a b d:σ}
    (h:Reaches f a b) (g:Reaches₁ f b d) : Reaches₁ f a d := by
  obtain ⟨m,hm⟩:=reachWitness h
  obtain ⟨n,hn⟩:=reachPosWitness g
  have e:= (runAdd (n:=n+1) hm).trans hn
  have eq:(n+1)+m=(n+m)+1:=(addComm cert (n+1) m).trans ((addSucc cert m n).trans (congrArg Nat.succ (addComm cert m n)))
  exact witnessReachPos (n:=n+m) (eq ▸ e)
theorem posToReach {σ:Type u} {f:σ→Option σ} {a b:σ} (h:Reaches₁ f a b) : Reaches f a b := by
  obtain ⟨n,e⟩:=reachPosWitness h
  exact witnessReach e
theorem reaches0Eq {σ:Type u} {f:σ→Option σ} {a b:σ} (h:f a=f b) : Reaches₀ f a b :=
  fun d e=>(reachesEqFirst h).mpr e
theorem posTo0 {σ:Type u} {f:σ→Option σ} {a b:σ} (h:Reaches₁ f a b) : Reaches₀ f a b :=
  fun d e=>joinPos h e
theorem reachTo0 {σ:Type u} {f:σ→Option σ} {a b:σ} (h:Reaches f a b) : Reaches₀ f a b :=
  fun d e=>leftJoinPos h e
theorem refinePos {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁:σ₁} {a₂:σ₂} (ha:tr a₁ a₂)
    {b₁:σ₁} (h:Reaches₁ f₁ a₁ b₁) : ∃ b₂,tr b₁ b₂ ∧ Reaches₁ f₂ a₂ b₂ := by
  induction h with
  | single h =>
    have e:=H ha
    change f₁ a₁=some _ at h
    rw [h] at e
    exact e
  | tail _ step ih =>
    obtain ⟨c₂,hc,hac⟩:=ih
    have e:=H hc
    change f₁ _=some _ at step
    rw [step] at e
    obtain ⟨d₂,hd,hcd⟩:=e
    exact ⟨d₂,hd,joinPos hac hcd⟩
theorem refineReach {σ₁:Type u} {σ₂:Type v} {f₁:σ₁→Option σ₁} {f₂:σ₂→Option σ₂}
    {tr:σ₁→σ₂→Prop} (H:Respects f₁ f₂ tr) {a₁:σ₁} {a₂:σ₂} (ha:tr a₁ a₂)
    {b₁:σ₁} (h:Reaches f₁ a₁ b₁) : ∃ b₂,tr b₁ b₂ ∧ Reaches f₂ a₂ b₂ := by
  induction h with
  | refl=>exact ⟨a₂,ha,.refl⟩
  | tail _ step ih =>
    obtain ⟨c₂,hc,hac⟩:=ih
    have e:=H hc
    change f₁ _=some _ at step
    rw [step] at e
    obtain ⟨d₂,hd,hcd⟩:=e
    exact ⟨d₂,hd,joinRun hac (posToReach hcd)⟩
end Peanlib.FiniteStateRefinement
