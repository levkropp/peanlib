
namespace Peanlib.ScopeListSum
universe u v w
theorem m2LenCF {α:Type u} {β:Type v} {γ:Type w} (f:α→Option β→γ) (l:List α) (r:List β) :
    (List.map₂Left f l r).length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>exact basicMapLengthCF (fun a=>f a none) (a::l)
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2PrimLenCF {α:Type u} {β:Type v} {γ:Type w} (f:α→Option β→γ) (l:List α) (r:List β) :
    (List.map₂Left' f l r).1.length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>exact basicMapLengthCF (fun a=>f a none) (a::l)
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2MapOptPA {α:Type u} {γ:Type w} (unshift:VecUnshift) (f:α→γ) (l:List α) (i:Nat) (h:i<l.length) :
    (l.map f).rotGetOpt i=some (f (l.get ⟨i,h⟩)) := by
  have hi:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ h
  exact (rotGetSome _ i hi).trans (congrArg some (basicMapReadPA unshift f l i h hi).symm)
theorem m2ReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→Option β→γ) (l:List α) (r:List β) (i:Nat) (h:i<l.length) :
    (List.map₂Left f l r).rotGetOpt i=some (f (l.get ⟨i,h⟩) (r.rotGetOpt i)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases r with
    | nil=>exact m2MapOptPA unshift (fun a=>f a none) (a::l) i h
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem m2PrimReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→Option β→γ) (l:List α) (r:List β) (i:Nat) (h:i<l.length) :
    (List.map₂Left' f l r).1.rotGetOpt i=some (f (l.get ⟨i,h⟩) (r.rotGetOpt i)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases r with
    | nil=>exact m2MapOptPA unshift (fun a=>f a none) (a::l) i h
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem m2PrimSndCF {α:Type u} {β:Type v} {γ:Type w} (f:α→Option β→γ) (l:List α) (r:List β) :
    (List.map₂Left' f l r).2=r.drop l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>exact ih r
theorem m2PrimEqPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (l:List α) (r:List β) :
    List.map₂Left f l r=(List.map₂Left' f l r).1 := by
  apply basicExtGetPA shift zero _ _ ((m2LenCF f l r).trans (m2PrimLenCF f l r).symm)
  intro i hi hj
  have hl:i<l.length:=m2LenCF f l r ▸ hi
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ReadPA unshift f l r i hl).trans ((m2PrimReadPA unshift f l r i hl).symm.trans (rotGetSome _ i hj))))
theorem m2LeftNilPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (l:List α) :
    List.map₂Left f l ([]:List β)=l.map (fun a=>f a none) := by
  apply basicExtGetPA shift zero _ _ ((m2LenCF f l []).trans (basicMapLengthCF _ l).symm)
  intro i hi hj
  have hl:i<l.length:=m2LenCF f l [] ▸ hi
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ReadPA unshift f l [] i hl).trans ((m2MapOptPA unshift _ l i hl).symm.trans (rotGetSome _ i hj))))
theorem m2EmptyPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (h:l.length=0) : l=[] := by
  apply basicExtGetPA shift zero _ _ h
  intro i hi hj
  exact False.elim (Nat.not_lt_zero _ hj)
theorem m2LeftEmptyPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α→Option β→γ) (r:List β) :
    List.map₂Left f [] r=[] := m2EmptyPA shift zero _ (m2LenCF f [] r)
theorem m2LeftConsPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (a:α) (b:β) (l:List α) (r:List β) :
    List.map₂Left f (a::l) (b::r)=f a (some b)::List.map₂Left f l r := by
  have he: (List.map₂Left f (a::l) (b::r)).length=(f a (some b)::List.map₂Left f l r).length:=
    (m2LenCF f (a::l) (b::r)).trans (congrArg Nat.succ (m2LenCF f l r).symm)
  apply basicExtGetPA shift zero _ _ he
  intro i hi hj
  have h:i<(a::l).length:=m2LenCF f (a::l) (b::r) ▸ hi
  cases i with
  | zero=>exact Option.some.inj ((rotGetSome _ 0 hi).symm.trans (m2ReadPA unshift f (a::l) (b::r) 0 h))
  | succ i=>
    have hl:i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
    have htail:i<(List.map₂Left f l r).length:=(m2LenCF f l r).symm ▸ hl
    exact Option.some.inj ((rotGetSome _ (i+1) hi).symm.trans ((m2ReadPA unshift f (a::l) (b::r) (i+1) h).trans ((m2ReadPA unshift f l r i hl).symm.trans (rotGetSome _ i htail))))
theorem m2PrimNilPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (l:List α) :
    List.map₂Left' f l ([]:List β)=(l.map (fun a=>f a none),[]) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f l []).symm.trans (m2LeftNilPA shift unshift zero f l)
  · rw [m2PrimSndCF]
    cases l <;> rfl
theorem m2PrimEmptyPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (r:List β) :
    List.map₂Left' f [] r=([],r) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f [] r).symm.trans (m2LeftEmptyPA shift zero f r)
  · exact m2PrimSndCF f [] r
theorem m2PrimConsPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β→γ) (a:α) (b:β) (l:List α) (r:List β) :
    List.map₂Left' f (a::l) (b::r)=(f a (some b)::(List.map₂Left' f l r).1,(List.map₂Left' f l r).2) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f (a::l) (b::r)).symm.trans ((m2LeftConsPA shift unshift zero f a b l r).trans (congrArg (List.cons _) (m2PrimEqPA shift unshift zero f l r)))
  · exact (m2PrimSndCF f (a::l) (b::r)).trans (m2PrimSndCF f l r).symm
theorem m2ZipBoundL {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) : (List.zipWith f l r).length≤l.length := by
  induction l generalizing r with
  | nil=>cases r <;> exact Nat.le_refl _
  | cons a l ih=>cases r with
    | nil=>exact Nat.zero_le _
    | cons b r=>exact Nat.succ_le_succ (ih r)
theorem m2ZipBoundR {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) : (List.zipWith f l r).length≤r.length := by
  induction l generalizing r with
  | nil=>cases r <;> exact Nat.zero_le _
  | cons a l ih=>cases r with
    | nil=>exact Nat.le_refl _
    | cons b r=>exact Nat.succ_le_succ (ih r)
theorem m2ZipReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→β→γ) (l:List α) (r:List β) (i:Nat) (hl:i<l.length) (hr:i<r.length) :
    (List.zipWith f l r).rotGetOpt i=some (f (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ hr)
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hl))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hr)))
theorem m2ZipFlipLenCF {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) :
    (List.zipWith (flip f) r l).length=(List.zipWith f l r).length := by
  induction l generalizing r with
  | nil=>cases r <;> rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2ZipFlipPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β→γ) (l:List α) (r:List β) :
    List.zipWith (flip f) r l=List.zipWith f l r := by
  apply basicExtGetPA shift zero _ _ (m2ZipFlipLenCF f l r)
  intro i hi hj
  have hl:i<l.length:=Nat.lt_of_lt_of_le hj (m2ZipBoundL f l r)
  have hr:i<r.length:=Nat.lt_of_lt_of_le hj (m2ZipBoundR f l r)
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ZipReadPA unshift (flip f) r l i hr hl).trans ((m2ZipReadPA unshift f l r i hl hr).symm.trans (rotGetSome _ i hj))))
theorem m2ZipNilLeftPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α→β→γ) (r:List β) :
    List.zipWith f [] r=[] := m2EmptyPA shift zero _ (Nat.le_zero.mp (m2ZipBoundL f [] r))
theorem m2ZipNilRightPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α→β→γ) (l:List α) :
    List.zipWith f l []=[] := m2EmptyPA shift zero _ (Nat.le_zero.mp (m2ZipBoundR f l []))
end Peanlib.ScopeListSum
