namespace Peanlib.ScopeListSum
universe u v w z
theorem permAuxFirstLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).1.length=ys.length+ts.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxFirstReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (t:α) (ts ys:List α) (r:List β) (f:List α→β) (i:Nat)
    (h:i<(List.permutationsAux2 t ts r ys f).1.length) (h':i<(ys++ts).length) :
    (List.permutationsAux2 t ts r ys f).1.get ⟨i,h⟩=(ys++ts).get ⟨i,h'⟩ := by
  induction ys generalizing f i with
  | nil=>rfl
  | cons a ys ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have j:i<(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      have j':i<(ys++ts).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h'))
      exact ih _ _ j j'
theorem permAuxFirstPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).1=ys++ts := by
  apply basicExtGetPA shift zero _ _ ((permAuxFirstLenCF t ts ys r f).trans (rotAppendLen ys ts).symm)
  exact permAuxFirstReadPA unshift t ts ys r f
theorem permAuxSecondConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r:List β) (y:α) (ys:List α) (f:List α→β) :
    (List.permutationsAux2 t ts r (y::ys) f).2=f (t::y::ys++ts)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2 := by
  change f (t::y::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2=_
  rw [permAuxFirstPA shift unshift zero]
  rfl
theorem permAuxSecondLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).2.length=ys.length+r.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxSecondAppendPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts [] ys f).2++r=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih _)
theorem permAuxSecondCompPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t [] r ys (fun x=>f (x++ts))).2=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero,rotAppendNil]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih (fun x=>f (a::x)))
theorem permAuxMapAppendCF {α:Type u} {β:Type v} (g:α→β) (ys ts:List α) : (ys++ts).map g=ys.map g++ts.map g := by
  induction ys with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (List.cons (g x)) ih
theorem permAuxMapPA {α:Type u} {β:Type v} {α':Type w} {β':Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (g:α→α') (g':β→β') (t:α) (ts ys:List α) (r:List β) (f:List α→β) (f':List α'→β') (H:∀ a,g' (f a)=f' (a.map g)) :
    (List.permutationsAux2 t ts r ys f).2.map g'=(List.permutationsAux2 (g t) (ts.map g) (r.map g') (ys.map g) f').2 := by
  induction ys generalizing f f' with
  | nil=>rfl
  | cons a ys ih=>
    change (List.permutationsAux2 t ts r (a::ys) f).2.map g'=(List.permutationsAux2 (g t) (ts.map g) (r.map g') (g a::ys.map g) f').2
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero]
    change g' (f (t::a::ys++ts)) :: _ = f' (g t::g a::ys.map g++ts.map g) :: _
    have e:g' (f (t::a::ys++ts))=f' (g t::g a::ys.map g++ts.map g) := by
      rw [H]
      congr 1
      have ea:=permAuxMapAppendCF g ys ts
      exact congrArg (List.cons (g t)) (congrArg (List.cons (g a)) ea)
    rw [e]
    exact congrArg (List.cons _) (ih (fun x=>f (a::x)) (fun x=>f' (g a::x)) (fun x=>H (a::x)))
theorem permMapIdCF {α:Type u} (l:List α) : l.map id=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem permAuxMapIdPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (f:List α→β) :
    (List.permutationsAux2 t ts [] ys id).2.map f=(List.permutationsAux2 t ts [] ys f).2 := by
  have e:=permAuxMapPA shift unshift zero id f t ts ys [] id f (fun a=>congrArg f (permMapIdCF a).symm)
  rw [permMapIdCF ts,permMapIdCF ys] at e
  exact e
theorem permAuxSpecPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).2=((List.permutationsAux2 t [] [] ys id).2.map fun x=>f (x++ts))++r := by
  rw [permAuxMapIdPA shift unshift zero,permAuxSecondCompPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
theorem permAuxPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (t:α) (ts:List α) :
    (List.permutations'Aux t ts).map (List.map f)=List.permutations'Aux (f t) (ts.map f) := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    change (f t::f a::ts.map f)::((List.permutations'Aux t ts).map (List.cons a)).map (List.map f)=(f t::f a::ts.map f)::(List.permutations'Aux (f t) (ts.map f)).map (List.cons (f a))
    apply congrArg (List.cons (f t::f a::ts.map f))
    rw [←ih,←basicMapComposePA shift unshift zero,←basicMapComposePA shift unshift zero]
    apply basicMapCongrPA shift unshift zero
    intro x _;rfl
theorem permAuxPrimeEqPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) :
    List.permutations'Aux t ts=(List.permutationsAux2 t [] [ts++[t]] ts id).2 := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    rw [permAuxSecondConsPA shift unshift zero]
    change (t::a::ts)::(List.permutations'Aux t ts).map (List.cons a)=(t::a::ts++[])::(List.permutationsAux2 t [] [(a::ts)++[t]] ts (fun x=>a::x)).2
    rw [rotAppendNil (t::a::ts)]
    apply congrArg (List.cons (t::a::ts))
    rw [ih,←permAuxSecondAppendPA shift unshift zero,permAuxMapAppendCF,permAuxMapIdPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
    rfl
end Peanlib.ScopeListSum
