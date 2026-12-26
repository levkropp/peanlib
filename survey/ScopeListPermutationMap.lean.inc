namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v
theorem permMapAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (ts is:List α) :
    (permAuxCF ts is).map (List.map f)=permAuxCF (ts.map f) (is.map f) := by
  apply recCF (C:=fun ts is=>(permAuxCF ts is).map (List.map f)=permAuxCF (ts.map f) (is.map f))
  · intro is;rw [auxNil];change []=permAuxCF [] (is.map f);exact (auxNil _).symm
  · intro t ts is ih1 ih2
    change (permAuxCF (t::ts) is).map (List.map f)=permAuxCF (f t::ts.map f) (is.map f)
    rw [auxCons,auxCons,permAuxFoldPA shift unshift zero,permAuxFoldPA shift unshift zero,permAuxMapAppendCF,permMapFlatMapCF,ih1]
    have e:(permCF is).map (List.map f)=permCF (is.map f):=congrArg (List.cons (is.map f)) ih2
    rw [←e,permFlatMapMapCF]
    apply congrArg (fun l=>l++permAuxCF (ts.map f) ((t::is).map f))
    apply permFlatMapCongrCF
    intro x
    exact permAuxMapPA shift unshift zero f (List.map f) t ts x [] id id (fun _=>rfl)
theorem permMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    (permCF l).map (List.map f)=permCF (l.map f) := congrArg (List.cons (l.map f)) (permMapAuxPA shift unshift zero f l [])
theorem permAuxSuffixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (s ts ys:List α) :
    (List.permutationsAux2 t s [] ys id).2.map (fun x=>x++ts)=(List.permutationsAux2 t (s++ts) [] ys id).2 := by
  have e:=(permAuxSpecPA shift unshift zero t s ys [] id).trans (rotAppendNil _)
  have e2:=(permAuxSpecPA shift unshift zero t (s++ts) ys [] id).trans (rotAppendNil _)
  rw [e,e2,←basicMapComposePA shift unshift zero]
  apply basicMapCongrPA shift unshift zero
  intro x _
  exact rotAppendAssoc x s ts
theorem permAuxAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is is' ts:List α) :
    permAuxCF (is++ts) is'=(permAuxCF is is').map (fun x=>x++ts)++permAuxCF ts (is.reverse++is') := by
  induction is generalizing is' with
  | nil=>rw [auxNil];rfl
  | cons t is ih=>
    change permAuxCF (t::(is++ts)) is'=(permAuxCF (t::is) is').map (fun x=>x++ts)++permAuxCF ts ((t::is).reverse++is')
    rw [auxCons,auxCons,permAuxFoldPA shift unshift zero,permAuxFoldPA shift unshift zero,ih,permAuxMapAppendCF,permMapFlatMapCF,rotReverseCons]
    rw [rotAppendAssoc,rotAppendAssoc]
    apply congrArg (fun l=>l++((permAuxCF is (t::is')).map (fun x=>x++ts)++permAuxCF ts (is.reverse++(t::is'))))
    apply permFlatMapCongrCF
    intro x
    exact (permAuxSuffixPA shift unshift zero t is ts x).symm
theorem permAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is ts:List α) :
    permCF (is++ts)=(permCF is).map (fun x=>x++ts)++permAuxCF ts is.reverse := by
  unfold permCF
  rw [permAuxAppendPA shift unshift zero,rotAppendNil]
  rfl
end Peanlib.ScopeListSum
