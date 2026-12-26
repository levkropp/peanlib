namespace Peanlib.ScopeListSum
universe u
theorem vecTraverseConsCF {F:Type u→Type u} [Applicative F] {α β:Type u} {n:Nat} (len:VecLenUnique) (f:α→F β) (a:α) (v:Vect α n) :
    List.Vector.traverse f (List.Vector.cons a v)=List.Vector.cons <$> f a <*> List.Vector.traverse f v := by
  cases v with
  | mk l h=>
    have e:l.length=n:=vecLenValue len ⟨l,h⟩
    cases e
    rfl
theorem vecTraverseIdCF {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (zero:VecZero) (v:Vect α n) :
    List.Vector.traverse (F:=Id) pure v=pure v := by
  induction n with
  | zero=>
    have e:v=List.Vector.nil:=vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
    cases e
    rfl
  | succ n ih=>
    calc
      _=List.Vector.traverse (F:=Id) pure (List.Vector.cons v.head v.tail):=congrArg (List.Vector.traverse (F:=Id) pure) (vecDecomp zero v).symm
      _=List.Vector.cons <$> (pure v.head:Id α) <*> List.Vector.traverse (F:=Id) pure v.tail:=vecTraverseConsCF len _ _ _
      _=pure (List.Vector.cons v.head v.tail):=by rw [ih];rfl
      _=pure v:=congrArg pure (vecDecomp zero v)
theorem vecTraverseMapCF {α β:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f:α→β) (v:Vect α n) :
    List.Vector.traverse (F:=Id) (fun x=>pure (f x)) v=pure (vecMap f v) := by
  induction n with
  | zero=>
    have e:v=List.Vector.nil:=vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
    cases e
    exact congrArg pure (vecMapNilValue outside f).symm
  | succ n ih=>
    calc
      _=List.Vector.traverse (F:=Id) (fun x=>pure (f x)) (List.Vector.cons v.head v.tail):=congrArg (List.Vector.traverse (F:=Id) (fun x=>pure (f x))) (vecDecomp zero v).symm
      _=List.Vector.cons <$> (pure (f v.head):Id β) <*> List.Vector.traverse (F:=Id) (fun x=>pure (f x)) v.tail:=vecTraverseConsCF len _ _ _
      _=pure (List.Vector.cons (f v.head) (vecMap f v.tail)):=by rw [ih];rfl
      _=pure (vecMap f (List.Vector.cons v.head v.tail)):=congrArg pure (vecMapConsValue len outside shift unshift zero f v.head v.tail).symm
      _=pure (vecMap f v):=congrArg (fun x=>pure (vecMap f x)) (vecDecomp zero v)
end Peanlib.ScopeListSum
