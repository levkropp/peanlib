
namespace Peanlib.ScopeListSum
universe u
theorem sym2ConsMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (x:α) (xs:List α) (z:Sym2 α) :
    z∈(x::xs).sym2↔z=s(x,x)∨(∃ y,y∈xs∧z=s(x,y))∨z∈xs.sym2 := by
  change z∈(s(x,x)::(xs.map (fun y=>s(x,y))++xs.sym2))↔_
  apply (basicConsMemPA shift unshift zero _ _ _).trans
  constructor
  · intro h
    cases h with
    | inl e=>exact Or.inl e
    | inr h=>cases (basicAppendMemPA shift unshift zero outside _ _ _).mp h with
      | inl h=>obtain ⟨y,hy,e⟩:=(basicMapMemPA shift unshift zero _ _ _).mp h;exact Or.inr (Or.inl ⟨y,hy,e.symm⟩)
      | inr h=>exact Or.inr (Or.inr h)
  · intro h
    cases h with
    | inl e=>exact Or.inl e
    | inr h=>cases h with
      | inl h=>obtain ⟨y,hy,e⟩:=h;exact Or.inr ((basicAppendMemPA shift unshift zero outside _ _ _).mpr (Or.inl ((basicMapMemPA shift unshift zero _ _ _).mpr ⟨y,hy,e.symm⟩)))
      | inr h=>exact Or.inr ((basicAppendMemPA shift unshift zero outside _ _ _).mpr (Or.inr h))
theorem sym2NilPA {α:Type u} (zero:VecZero) (xs:List α) : xs.sym2=[]↔xs=[] := by
  cases xs with
  | nil=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons a l=>
    constructor
    · intro e
      have hp:0<(a::l).sym2.length:=(nLtIff _ _).mp (zero ((l.map (fun y=>s(a,y))++l.sym2).length))
      exact False.elim (Nat.not_lt_zero _ ((congrArg List.length e) ▸ hp))
    · intro e; cases e
theorem sym2SubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {xs ys:List α} (h:xs.Sublist ys) :
    xs.sym2.Sublist ys.sym2 := by
  induction h with
  | slnil=>exact List.Sublist.slnil
  | @cons l t a h ih=>
    change l.sym2.Sublist ((a::t).map (fun y=>s(a,y))++t.sym2)
    exact basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (flattenSubAppendCF (basicNilSubCF _) ih))
  | @cons_cons l t a h ih=>
    change ((a::l).map (fun y=>s(a,y))++l.sym2).Sublist ((a::t).map (fun y=>s(a,y))++t.sym2)
    have hrow:=flattenSubMapCF (fun y=>s(a,y)) (List.Sublist.cons_cons a h)
    exact basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (flattenSubAppendCF hrow ih))
end Peanlib.ScopeListSum
