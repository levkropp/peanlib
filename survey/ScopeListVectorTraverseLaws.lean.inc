namespace Peanlib.ScopeListSum
universe u
theorem vecTraverseNatCF {F G:Type u→Type u} [Applicative F] [Applicative G] [LawfulApplicative G] [LawfulApplicative F]
    {α β:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (zero:VecZero) (η:ApplicativeTransformation F G) (f:α→F β) (v:Vect α n) :
    η.app _ (List.Vector.traverse f v)=List.Vector.traverse (fun x=>η.app _ (f x)) v := by
  induction n with
  | zero=>
    have e:v=List.Vector.nil:=vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
    cases e
    exact η.preserves_pure _
  | succ n ih=>
    let a:=v.head
    let t:Vect α n:=v.tail
    have e:List.Vector.cons a t=v:=vecDecomp zero v
    calc
      _=η.app _ (List.Vector.traverse f (List.Vector.cons a t)):=congrArg (fun x=>η.app _ (List.Vector.traverse f x)) e.symm
      _=η.app _ (List.Vector.cons <$> f a <*> List.Vector.traverse f t):=congrArg (η.app _) (vecTraverseConsCF len f a t)
      _=η.app _ (List.Vector.cons <$> f a) <*> η.app _ (List.Vector.traverse f t):=η.preserves_seq (List.Vector.cons <$> f a) (List.Vector.traverse f t)
      _=List.Vector.cons <$> η.app _ (f a) <*> List.Vector.traverse (fun x=>η.app _ (f x)) t:=
        congrArg₂ (fun p q=>p <*> q) (η.preserves_map List.Vector.cons (f a)) (ih t)
      _=List.Vector.traverse (fun x=>η.app _ (f x)) (List.Vector.cons a t):=(vecTraverseConsCF len (fun x=>η.app β (f x)) a t).symm
      _=List.Vector.traverse (fun x=>η.app _ (f x)) v:=congrArg (List.Vector.traverse (fun x=>η.app _ (f x))) e
end Peanlib.ScopeListSum
