namespace Peanlib.FunctionIterate
open Function
universe u v
abbrev C := type_of% Replay.exportedNegative
theorem addComm (c:C) (a b:Nat) : a+b=b+a := Decidable.byContradiction (fun no=>c (fun h _=>no (h a b)))
theorem addSucc (c:C) (a b:Nat) : a+b.succ=(a+b).succ := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun h _=>no (h a b))))
theorem mulSucc (c:C) (a b:Nat) : a*b.succ=a*b+a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b)))))
theorem mulComm (c:C) (a b:Nat) : a*b=b*a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b))))))
theorem addAssoc (c:C) (a b d:Nat) : (a+b)+d=a+(b+d) := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b d)))))))
theorem addZero (c:C) (a:Nat) : a+0=a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a))))))))
theorem mulZero (c:C) (a:Nat) : a*0=0 := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>no (h a))))))))
theorem itAdd (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[m+n]=f^[m] ∘ f^[n] := by
  induction n with
  | zero=>rw [addZero c]; rfl
  | succ n ih=>rw [addSucc c]; change f^[m+n] ∘ f=f^[m] ∘ (f^[n] ∘ f); rw [ih];rfl

theorem itAddApply (c:C) {α:Type u} (f:α→α) (m n:Nat) (x:α) : f^[m+n] x=f^[m] (f^[n] x) := congrFun (itAdd c f m n) x

theorem itMul (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[m*n]=f^[m]^[n] := by
  induction n with
  | zero=>rw [mulZero c];rfl
  | succ n ih=>rw [mulSucc c,itAdd c,ih];rfl

theorem itRight (c:C) {α:Type u} (f:α→α) (n:Nat) : f^[n.succ]=f ∘ f^[n] := by
  change f^[n+1]=f ∘ f^[n]
  rw [addComm c n 1,itAdd c];rfl

theorem itRightApply (c:C) {α:Type u} (f:α→α) (n:Nat) (x:α) : f^[n.succ] x=f (f^[n] x) := congrFun (itRight c f n) x

theorem itIndexComm (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[n]^[m]=f^[m]^[n] :=
  (itMul c f n m).symm.trans ((congrArg (Nat.iterate f) (mulComm c n m)).trans (itMul c f m n))

theorem itSameComm (c:C) {α:Type u} (f:α→α) (m n:Nat) : Function.Commute f^[m] f^[n] := fun x=>
  (itAddApply c f m n x).symm.trans ((congrArg (fun k=>f^[k] x) (addComm c m n)).trans (itAddApply c f n m x))

theorem itFixed (c:C) {α:Type u} {f:α→α} {x:α} (h:f x=x) (n:Nat) : f^[n] x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (itRightApply c f n x).trans ((congrArg f ih).trans h)

theorem itInjective (c:C) {α:Type u} {f:α→α} (h:Function.Injective f) (n:Nat) : Function.Injective f^[n] := by
  induction n with
  | zero=>intro x y e;exact e
  | succ n ih=>intro x y e;rw [itRightApply c,itRightApply c] at e; exact ih (h e)

theorem itSurjective (c:C) {α:Type u} {f:α→α} (h:Function.Surjective f) (n:Nat) : Function.Surjective f^[n] := by
  induction n with
  | zero=>intro x;exact ⟨x,rfl⟩
  | succ n ih=>intro x;obtain ⟨y,e⟩:=h x;obtain ⟨z,k⟩:=ih y;exact ⟨z,(itRightApply c f n z).trans ((congrArg f k).trans e)⟩

theorem itLeftInverse (c:C) {α:Type u} {f g:α→α} (h:Function.LeftInverse g f) (n:Nat) : Function.LeftInverse g^[n] f^[n] := by
  induction n with
  | zero=>intro x;rfl
  | succ n ih=>intro x;change g^[n] (g (f^[n.succ] x))=x;rw [itRightApply c f,h];exact ih x

theorem itSemi (c:C) {α:Type u} {β:Type v} {f:α→β} {ga:α→α} {gb:β→β} (h:Function.Semiconj f ga gb) (n:Nat) : Function.Semiconj f ga^[n] gb^[n] := by
  induction n with
  | zero=>intro x;rfl
  | succ n ih=>intro x;rw [itRightApply c ga,itRightApply c gb,h,ih]

theorem itSemiLeft (c:C) {α:Type u} {f:α→α} {g:Nat→α→α} (h:∀ n,Function.Semiconj f (g n) (g (n+1))) (n k:Nat) : Function.Semiconj f^[n] (g k) (g (n+k)) := by
  induction n generalizing k with
  | zero=>intro x;rw [addComm c 0 k,addZero c];rfl
  | succ n ih=>intro x;change f^[n] (f (g k x))=g (n.succ+k) (f^[n] (f x));rw [h k,ih (k+1)];have e:n.succ+k=n+(k+1):=(addComm c n.succ k).trans ((addSucc c k n).trans ((congrArg Nat.succ (addComm c k n)).trans (addSucc c n k).symm));rw [e]

theorem itCommLeft (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (n:Nat) : Function.Commute f^[n] g := fun x=>(itSemi c (fun x=>(h x).symm : Function.Commute g f) n x).symm

theorem itCommBoth (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (m n:Nat) : Function.Commute f^[m] g^[n] := itSemi c (itCommLeft c h m) n

theorem itCommEq (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (n:Nat) {x:α} (hx:f x=g x) : f^[n] x=g^[n] x := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRightApply c f,itRightApply c g,ih]; exact (itSemi c h n x).trans ((congrArg (g^[n]) hx).trans (itSameComm c g n 1 x))
end Peanlib.FunctionIterate
