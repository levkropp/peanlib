namespace Peanlib.ScopeListSum
universe u
theorem rotProdSetCancelCF {α:Type u} [CommMonoid α] (inv:α→α) (cancel:∀ a,a*inv a=1)
    (l:List α) (i:Nat) (a:α) (hi:i<l.length) :
    (l.set i a).prod=l.prod*inv (l.get ⟨i,hi⟩)*a := by
  let old:=l.get ⟨i,hi⟩
  have e:l.prod=(l.take i).prod*old*(l.drop (i+1)).prod:=
    (congrArg List.prod (rotSetOriginal l i hi)).symm.trans (rotProdSetCF l i old hi)
  rw [rotProdSetCF l i a hi,e]
  change (l.take i).prod*a*(l.drop (i+1)).prod=((l.take i).prod*old*(l.drop (i+1)).prod)*inv old*a
  have ep:((l.take i).prod*old*(l.drop (i+1)).prod)*inv old=(l.take i).prod*(l.drop (i+1)).prod := calc
    _=((l.take i).prod*old)*((l.drop (i+1)).prod*inv old):=mul_assoc _ _ _
    _=((l.take i).prod*(l.drop (i+1)).prod)*(old*inv old):=mulSwapMidCF _ _ _ _
    _=_:=by rw [cancel,mul_one]
  rw [ep]
  exact mulSwapRightCF _ _ _
theorem rotSumSetCancelCF {α:Type u} [AddCommMonoid α] (neg:α→α) (cancel:∀ a,a+neg a=0)
    (l:List α) (i:Nat) (a:α) (hi:i<l.length) :
    (l.set i a).sum=l.sum+neg (l.get ⟨i,hi⟩)+a := by
  let old:=l.get ⟨i,hi⟩
  have e:l.sum=(l.take i).sum+old+(l.drop (i+1)).sum:=
    (congrArg List.sum (rotSetOriginal l i hi)).symm.trans (rotSumSetCF l i old hi)
  rw [rotSumSetCF l i a hi,e]
  change (l.take i).sum+a+(l.drop (i+1)).sum=((l.take i).sum+old+(l.drop (i+1)).sum)+neg old+a
  have ep:((l.take i).sum+old+(l.drop (i+1)).sum)+neg old=(l.take i).sum+(l.drop (i+1)).sum := calc
    _=((l.take i).sum+old)+((l.drop (i+1)).sum+neg old):=add_assoc _ _ _
    _=((l.take i).sum+(l.drop (i+1)).sum)+(old+neg old):=addSwapMidCF _ _ _ _
    _=_:=by rw [cancel,add_zero]
  rw [ep]
  exact addSwapRightCF _ _ _
def vecProdWith {α:Type u} (M:CommMonoid α) (l:List α) : α := letI := M;l.prod
def vecMulWith {α:Type u} (M:CommMonoid α) (a b:α) : α := letI := M;a*b
def vecSumWith {α:Type u} (M:AddCommMonoid α) (l:List α) : α := letI := M;l.sum
def vecAddWith {α:Type u} (M:AddCommMonoid α) (a b:α) : α := letI := M;a+b
def vecGroupInv {α:Type u} (g:CommGroup α) (a:α) : α := @Inv.inv α (@DivInvMonoid.toInv α (@Group.toDivInvMonoid α (@CommGroup.toGroup α g))) a
def vecGroupNeg {α:Type u} (g:AddCommGroup α) (a:α) : α := @Neg.neg α (@SubNegMonoid.toNeg α (@AddGroup.toSubNegMonoid α (@AddCommGroup.toAddGroup α g))) a
@[instance_reducible] def vecCommMonoid {α:Type u} (g:CommGroup α) : CommMonoid α := @CommGroup.toCommMonoid α g
@[instance_reducible] def vecAddCommMonoid {α:Type u} (g:AddCommGroup α) : AddCommMonoid α := @AddCommGroup.toAddCommMonoid α g
def vecOneWith {α:Type u} (M:CommMonoid α) : α := letI := M;1
def vecZeroWith {α:Type u} (M:AddCommMonoid α) : α := letI := M;0
theorem vecMulCommWith {α:Type u} (M:CommMonoid α) (a b:α) : vecMulWith M a b=vecMulWith M b a := by
  let _ : CommMonoid α := M
  exact mul_comm a b
theorem vecAddCommWith {α:Type u} (M:AddCommMonoid α) (a b:α) : vecAddWith M a b=vecAddWith M b a := by
  let _ : AddCommMonoid α := M
  exact add_comm a b
theorem vecCancelInvCF {α:Type u} (g:CommGroup α) (a:α) :
    vecMulWith (vecCommMonoid g) a (vecGroupInv g a)=vecOneWith (vecCommMonoid g) :=
  (vecMulCommWith (vecCommMonoid g) a (vecGroupInv g a)).trans (@Group.inv_mul_cancel α (@CommGroup.toGroup α g) a)
theorem vecCancelNegCF {α:Type u} (g:AddCommGroup α) (a:α) :
    vecAddWith (vecAddCommMonoid g) a (vecGroupNeg g a)=vecZeroWith (vecAddCommMonoid g) :=
  (vecAddCommWith (vecAddCommMonoid g) a (vecGroupNeg g a)).trans (@AddGroup.neg_add_cancel α (@AddCommGroup.toAddGroup α g) a)
theorem vecProdSetInvCF {α:Type u} {n:Nat} (g:CommGroup α) (len:VecLenUnique) (v:Vect α n) (i:Fin n) (a:α) :
    vecProdWith (vecCommMonoid g) (vecSet v i a).toList=
      vecMulWith (vecCommMonoid g) (vecMulWith (vecCommMonoid g) (vecProdWith (vecCommMonoid g) v.toList) (vecGroupInv g (v.get i))) a :=
  @rotProdSetCancelCF α (vecCommMonoid g) (vecGroupInv g) (vecCancelInvCF g) v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)
theorem vecSumSetNegCF {α:Type u} {n:Nat} (g:AddCommGroup α) (len:VecLenUnique) (v:Vect α n) (i:Fin n) (a:α) :
    vecSumWith (vecAddCommMonoid g) (vecSet v i a).toList=
      vecAddWith (vecAddCommMonoid g) (vecAddWith (vecAddCommMonoid g) (vecSumWith (vecAddCommMonoid g) v.toList) (vecGroupNeg g (v.get i))) a :=
  @rotSumSetCancelCF α (vecAddCommMonoid g) (vecGroupNeg g) (vecCancelNegCF g) v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)
end Peanlib.ScopeListSum
