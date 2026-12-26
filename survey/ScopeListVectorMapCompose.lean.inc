namespace Peanlib.ScopeListSum
universe u v w z
theorem rotMapMemCF {α:Type u} {β:Type v} (f:α→β) {x:α} {l:List α} (h:x∈l) : f x∈l.map f := by
  induction h with
  | head=>exact List.Mem.head _
  | tail a h ih=>exact List.Mem.tail _ ih
theorem vecMapMemCF {α:Type u} {β:Type v} {n:Nat} (f:α→β) (xs:Vect α n) {x:α} (hx:x∈xs.toList) : f x∈(vecMap f xs).toList :=
  rotMapMemCF f hx
theorem vecMapMapCF {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (f:β→γ) (g:α→β) :
    vecMap f (vecMap g xs)=vecMap (fun x=>f (g x)) xs := by
  apply vecExt outside;intro i
  rw [vecMapGet len,vecMapGet len,vecMapGet len]
theorem vecMapPmapCF {α:Type u} {β:Type v} {γ:Type w} {n:Nat} {p:α→Prop} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (f:β→γ) (g:(a:α)→p a→β) (H:∀x∈xs.toList,p x) :
    vecMap f (vecPmap g xs H)=vecPmap (fun x hx=>f (g x hx)) xs H := by
  apply vecExt outside;intro i
  calc
    _=f ((vecPmap g xs H).get i):=vecMapGet len _ _ _
    _=f (g (xs.get i) (H _ (vecMemberGet xs i))):=congrArg f (vecPmapGet len g xs H i)
    _=(vecPmap (fun x hx=>f (g x hx)) xs H).get i:=(vecPmapGet len (fun x hx=>f (g x hx)) xs H i).symm
theorem vecPmapMapCF {α:Type u} {β:Type v} {γ:Type w} {n:Nat} {p:β→Prop} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (f:(b:β)→p b→γ) (g:α→β) (H:∀x∈(vecMap g xs).toList,p x) :
    vecPmap f (vecMap g xs) H=vecPmap (fun x hx=>f (g x) hx) xs (fun x hx=>H (g x) (vecMapMemCF g xs hx)) := by
  apply vecExt outside;intro i
  calc
    _=f ((vecMap g xs).get i) (H _ (vecMemberGet _ i)):=vecPmapGet len f _ H i
    _=f (g (xs.get i)) (H _ (vecMapMemCF g xs (vecMemberGet xs i))):=vecDepCongr f (vecMapGet len g xs i) _ _
    _=(vecPmap (fun x hx=>f (g x) hx) xs (fun x hx=>H (g x) (vecMapMemCF g xs hx))).get i:=(vecPmapGet len (fun x hx=>f (g x) hx) xs (fun x hx=>H (g x) (vecMapMemCF g xs hx)) i).symm
theorem vecMapTwoLeftCF {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:γ→β→ζ) (g:α→γ) :
    vecMapTwo f (vecMap g xs) ys=vecMapTwo (fun x y=>f (g x) y) xs ys := by
  apply vecExt outside;intro i
  rw [vecMapTwoGet len,vecMapGet len,vecMapTwoGet len]
theorem vecMapTwoRightCF {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→γ→ζ) (g:β→γ) :
    vecMapTwo f xs (vecMap g ys)=vecMapTwo (fun x y=>f x (g y)) xs ys := by
  apply vecExt outside;intro i
  rw [vecMapTwoGet len,vecMapGet len,vecMapTwoGet len]
theorem vecMapOfTwoCF {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:γ→ζ) (g:α→β→γ) :
    vecMap f (vecMapTwo g xs ys)=vecMapTwo (fun x y=>f (g x y)) xs ys := by
  apply vecExt outside;intro i
  rw [vecMapGet len,vecMapTwoGet len,vecMapTwoGet len]
end Peanlib.ScopeListSum
