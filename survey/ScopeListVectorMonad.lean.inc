namespace Peanlib.ScopeListSum
universe u v w
def vecMOfFn {m:Type u→Type v} [Monad m] {α:Type u} : ∀ {n:Nat},(Fin n→m α)→m (Vect α n)
  | 0,_=>pure List.Vector.nil
  | n+1,f=>do
    let a←f (vecZeroIdx n)
    let v←vecMOfFn (fun i=>f i.succ)
    pure (List.Vector.cons a v)
theorem vecMOfFnPure {m:Type u→Type v} [Monad m] [LawfulMonad m] {α:Type u}
    (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) :
    vecMOfFn (m:=m) (fun i=>pure (f i))=pure (vecOfFn f) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (pure (f (vecZeroIdx n)) >>= fun a=> (vecMOfFn (m:=m) (fun i:Fin n=>pure (f i.succ)) >>= fun v=>pure (List.Vector.cons a v)))=pure (vecOfFn f)
    rw [pure_bind,ih (fun i:Fin n=>f i.succ),pure_bind]
    apply congrArg pure
    apply vecExt outside
    intro i
    obtain ⟨j,jh⟩:=i
    cases j with
    | zero=>exact (vecConsHeadValue zero _ _).trans (vecOfFnGetValue shift unshift zero _ f ⟨0,jh⟩).symm
    | succ j=>
      let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
      change (List.Vector.cons _ _).get k.succ=(vecOfFn f).get k.succ
      exact (vecConsSuccValue shift _ _ k).trans ((vecOfFnGetValue shift unshift zero _ _ k).trans (vecOfFnGetValue shift unshift zero _ f k.succ).symm)
def vecMmap {m:Type u→Type v} [Monad m] {α:Type w} {β:Type u} (f:α→m β) : ∀ {n:Nat},Vect α n→m (Vect β n)
  | 0,_=>pure List.Vector.nil
  | _+1,xs=>do let a←f xs.head;let v←vecMmap f xs.tail;pure (List.Vector.cons a v)
theorem vecMmapCons {m:Type u→Type v} [Monad m] {α:Type w} {β:Type u} {n:Nat}
    (outside:VecOutside) (shift:VecShift) (zero:VecZero) (f:α→m β) (a:α) (v:Vect α n) :
    vecMmap f (List.Vector.cons a v)=(do let h←f a;let t←vecMmap f v;pure (List.Vector.cons h t)) := by
  change (do let h←f (List.Vector.cons a v).head;let t←vecMmap f (List.Vector.cons a v).tail;pure (List.Vector.cons h t))=_
  rw [vecHeadConsValue zero,vecTailConsValue outside shift]
  rfl
theorem vecMmapZero {m:Type u→Type v} [Monad m] {α:Type w} {β:Type u}
    (outside:VecOutside) (f:α→m β) (v:Vect α 0) :
    vecMmap f v=pure List.Vector.nil := by
  have e:v=List.Vector.nil:=vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
  exact (congrArg (vecMmap f) e).trans rfl
end Peanlib.ScopeListSum
