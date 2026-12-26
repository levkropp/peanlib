namespace Peanlib.ScopeListSum
universe u
theorem rotSetOriginal {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.set i (l.get ⟨i,hi⟩)=l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.lt_of_succ_lt_succ hi))
theorem rotProdSetCF {α:Type u} [Monoid α] (l:List α) (i:Nat) (a:α) (hi:i<l.length) :
    (l.set i a).prod=(l.take i).prod*a*(l.drop (i+1)).prod := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>
      change a*l.prod=(1*a)*l.prod
      rw [one_mul]
    | succ i=>
      change b*(l.set i a).prod=(b*(l.take i).prod)*a*(l.drop (i+1)).prod
      rw [ih i (Nat.lt_of_succ_lt_succ hi)]
      rw [mul_assoc,mul_assoc]
      exact (mul_assoc b (l.take i).prod (a*(l.drop (i+1)).prod)).symm
theorem vecProdSetCF {α:Type u} [Monoid α] {n:Nat} (len:VecLenUnique) (v:Vect α n) (i:Fin n) (a:α) :
    (vecSet v i a).toList.prod=(vecTake i.val v).toList.prod*a*(vecDrop (i.val+1) v).toList.prod :=
  rotProdSetCF v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)
theorem mulSwapMidCF {α:Type u} [CommMonoid α] (a b c d:α) : (a*b)*(c*d)=(a*c)*(b*d) := calc
  _=a*(b*(c*d)):=mul_assoc _ _ _
  _=a*((b*c)*d):=congrArg (a*·) (mul_assoc b c d).symm
  _=a*((c*b)*d):=congrArg (fun t=>a*(t*d)) (mul_comm b c)
  _=a*(c*(b*d)):=congrArg (a*·) (mul_assoc c b d)
  _=_:=(mul_assoc a c (b*d)).symm
theorem mulSwapRightCF {α:Type u} [CommMonoid α] (a b c:α) : (a*b)*c=(a*c)*b := calc
  _=a*(b*c):=mul_assoc _ _ _
  _=a*(c*b):=congrArg (a*·) (mul_comm b c)
  _=_:=(mul_assoc _ _ _).symm
theorem rotProdZipCF {α:Type u} [CommMonoid α] (l r:List α) (h:l.length=r.length) :
    l.prod*r.prod=(List.zipWith (·*·) l r).prod := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>change 1*1=1;exact one_mul _
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>
      change (a*l.prod)*(b*r.prod)=(a*b)*(List.zipWith (·*·) l r).prod
      calc
        _=(a*b)*(l.prod*r.prod):=mulSwapMidCF _ _ _ _
        _=_:=congrArg (a*b*·) (ih r (Nat.succ.inj h))
theorem vecProdZipCF {α:Type u} [CommMonoid α] {n:Nat} (len:VecLenUnique) (x y:Vect α n) :
    x.toList.prod*y.toList.prod=(vecMapTwo (·*·) x y).toList.prod :=
  rotProdZipCF x.val y.val ((vecLenValue len x).trans (vecLenValue len y).symm)
theorem rotSumSetCF {α:Type u} [AddMonoid α] (l:List α) (i:Nat) (a:α) (hi:i<l.length) :
    (l.set i a).sum=(l.take i).sum+a+(l.drop (i+1)).sum := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>
      change a+l.sum=(0+a)+l.sum
      rw [zero_add]
    | succ i=>
      change b+(l.set i a).sum=(b+(l.take i).sum)+a+(l.drop (i+1)).sum
      rw [ih i (Nat.lt_of_succ_lt_succ hi)]
      rw [add_assoc,add_assoc]
      exact (add_assoc b (l.take i).sum (a+(l.drop (i+1)).sum)).symm
theorem vecSumSetCF {α:Type u} [AddMonoid α] {n:Nat} (len:VecLenUnique) (v:Vect α n) (i:Fin n) (a:α) :
    (vecSet v i a).toList.sum=(vecTake i.val v).toList.sum+a+(vecDrop (i.val+1) v).toList.sum :=
  rotSumSetCF v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)
theorem addSwapMidCF {α:Type u} [AddCommMonoid α] (a b c d:α) : (a+b)+(c+d)=(a+c)+(b+d) := calc
  _=a+(b+(c+d)):=add_assoc _ _ _
  _=a+((b+c)+d):=congrArg (a+·) (add_assoc b c d).symm
  _=a+((c+b)+d):=congrArg (fun t=>a+(t+d)) (add_comm b c)
  _=a+(c+(b+d)):=congrArg (a+·) (add_assoc c b d)
  _=_:=(add_assoc a c (b+d)).symm
theorem addSwapRightCF {α:Type u} [AddCommMonoid α] (a b c:α) : (a+b)+c=(a+c)+b := calc
  _=a+(b+c):=add_assoc _ _ _
  _=a+(c+b):=congrArg (a+·) (add_comm b c)
  _=_:=(add_assoc _ _ _).symm
theorem rotSumZipCF {α:Type u} [AddCommMonoid α] (l r:List α) (h:l.length=r.length) :
    l.sum+r.sum=(List.zipWith (·+·) l r).sum := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>change 0+0=0;exact zero_add _
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>
      change (a+l.sum)+(b+r.sum)=(a+b)+(List.zipWith (·+·) l r).sum
      calc
        _=(a+b)+(l.sum+r.sum):=addSwapMidCF _ _ _ _
        _=_:=congrArg (a+b+·) (ih r (Nat.succ.inj h))
theorem vecSumZipCF {α:Type u} [AddCommMonoid α] {n:Nat} (len:VecLenUnique) (x y:Vect α n) :
    x.toList.sum+y.toList.sum=(vecMapTwo (·+·) x y).toList.sum :=
  rotSumZipCF x.val y.val ((vecLenValue len x).trans (vecLenValue len y).symm)
end Peanlib.ScopeListSum
