namespace Peanlib.FunctionIterate
open Function
universe u v w

theorem itId (c:C) {α:Type u} (n:Nat) : (id:α→α)^[n]=id := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRight c,ih];rfl

theorem itInvariant (c:C) {α:Type u} {β:Type v} {f:α→α} {g:α→β} (h:g ∘ f=g) (n:Nat) : g ∘ f^[n]=g := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRight c];change (g ∘ f) ∘ f^[n]=g;rw [h];exact ih

theorem itSemi2 (c:C) {α:Type u} {f:α→α} {op:α→α→α} (h:Function.Semiconj₂ f op op) (n:Nat) : Function.Semiconj₂ f^[n] op op := by
  induction n with
  | zero=>intro x y;rfl
  | succ n ih=>intro x y;rw [itRightApply c,itRightApply c f n x,itRightApply c f n y,ih,h]

theorem itAddEq (c:C) {α:Type u} {f:α→α} {m n:Nat} {a:α} (hf:Function.Injective f) : f^[m+n] a=f^[n] a ↔ f^[m] a=a := by
  rw [addComm c m n,itAddApply c]
  exact ⟨fun e=>itInjective c hf n e,fun h=>congrArg (f^[n]) h⟩

theorem itFoldl (c:C) {α:Type u} {β:Type v} (f:α→α) (a:α) (l:List β) : l.foldl (fun b _=>f b) a=f^[l.length] a := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>change l.foldl (fun b _=>f b) (f a)=f^[l.length.succ] a;exact (ih (f a)).trans ((itSameComm c f l.length 1 a).trans (itRightApply c f l.length a).symm)

theorem itFoldr (c:C) {α:Type u} {β:Type v} (f:β→β) (a:β) (l:List α) : l.foldr (fun _=>f) a=f^[l.length] a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>change f (l.foldr (fun _=>f) a)=f^[l.length.succ] a;exact (congrArg f ih).trans (itRightApply c f l.length a).symm

theorem itPi (c:C) {ι:Type u} {α:ι→Type v} (f:∀ i,α i→α i) (n:Nat) : (Pi.map f)^[n]=Pi.map (fun i=>(f i)^[n]) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (Pi.map f)^[n+1]=Pi.map (fun i=>(f i)^[n.succ]);rw [itAdd c,ih];rfl
end Peanlib.FunctionIterate
