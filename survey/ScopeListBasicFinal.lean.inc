namespace Peanlib.ScopeListSum
universe u v w
theorem basicMapComposePA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (h:β→γ) (g:α→β) (l:List α) : l.map (h∘g)=(l.map g).map h := by
  apply basicExtGetPA shift zero _ _ ((basicMapLengthCF (h∘g) l).trans ((basicMapLengthCF h (l.map g)).trans (basicMapLengthCF g l)).symm)
  intro i hi hj
  have hl:i<l.length:=basicMapLengthCF (h∘g) l ▸ hi
  have hm:i<(l.map g).length:=(basicMapLengthCF g l).symm ▸ hl
  exact (basicMapReadPA unshift (h∘g) l i hl hi).symm.trans ((congrArg h (basicMapReadPA unshift g l i hl hm)).trans (basicMapReadPA unshift h (l.map g) i hm hj))
theorem basicAppendNilRightPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) : l++[]=l := by
  apply basicExtGetPA shift zero _ _ (rotAppendLen l [])
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome (l++[]) i hi,←rotGetSome l i hj]
  exact rotGetAppendLeft l [] i hj
theorem basicAppendAssocPA {α:Type u} (shift:VecShift) (zero:VecZero) (l t s:List α) : (l++t)++s=l++(t++s) := by
  have e:((l++t)++s).length=(l++(t++s)).length:=by rw [rotAppendLen,rotAppendLen l t,rotAppendLen l (t++s),rotAppendLen t s,Nat.add_assoc]
  apply basicExtGetPA shift zero _ _ e
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome ((l++t)++s) i hi,←rotGetSome (l++(t++s)) i hj]
  by_cases hs:i<l.length
  · have hlt:i<(l++t).length:=by rw [rotAppendLen];exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
    rw [rotGetAppendLeft (l++t) s i hlt,rotGetAppendLeft l t i hs,rotGetAppendLeft l (t++s) i hs]
  · obtain ⟨j,ej⟩:=Nat.le.dest (Nat.le_of_not_gt hs)
    rw [←ej]
    by_cases ht:j<t.length
    · have hlt:l.length+j<(l++t).length:=by rw [rotAppendLen];exact Nat.add_lt_add_left ht _
      rw [rotGetAppendLeft (l++t) s _ hlt,rotGetAppendAt l t j,rotGetAppendAt l (t++s) j,rotGetAppendLeft t s j ht]
    · obtain ⟨k,ek⟩:=Nat.le.dest (Nat.le_of_not_gt ht)
      rw [←ek]
      calc
       ((l++t)++s).rotGetOpt (l.length+(t.length+k)) = ((l++t)++s).rotGetOpt ((l++t).length+k) := by rw [rotAppendLen,Nat.add_assoc]
       _ = s.rotGetOpt k := rotGetAppendAt (l++t) s k
       _ = (t++s).rotGetOpt (t.length+k) := (rotGetAppendAt t s k).symm
       _ = (l++(t++s)).rotGetOpt (l.length+(t.length+k)) := (rotGetAppendAt l (t++s) _).symm
end Peanlib.ScopeListSum
