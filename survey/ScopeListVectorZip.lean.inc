namespace Peanlib.ScopeListSum
universe u v w
theorem vecZipListPA {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (f:α→β→γ) (x:Vect α n) (y:Vect β n) :
    (vecMapTwo f x y).toList=List.zipWith f x.toList y.toList := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · calc
      _=some ((vecMapTwo f x y).get ⟨i,hi⟩):=vecOptChecked len _ i hi
      _=some (f (x.get ⟨i,hi⟩) (y.get ⟨i,hi⟩)):=congrArg some (vecMapTwoGet len f x y ⟨i,hi⟩)
      _=(List.zipWith f x.toList y.toList).rotGetOpt i:=(congrArg some (vecMapTwoGet len f x y ⟨i,hi⟩)).symm.trans ((vecOptChecked len (vecMapTwo f x y) i hi).symm)
  · have h:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecMapTwo f x y).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem vecZipTailPA {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (f:α→β→γ) (x:Vect α n) (y:Vect β n) :
    (vecMapTwo f x y).tail=vecMapTwo f x.tail y.tail := by
  apply vecExt outside;intro i
  rw [vecTailGetValue shift,vecMapTwoGet len,vecMapTwoGet len,vecTailGetValue shift,vecTailGetValue shift]
end Peanlib.ScopeListSum
