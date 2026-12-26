namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckLengthAppend (l r:List DyckStep) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

abbrev DyckNestedLaw := ∀ c d e f L i u v,DyckPrefix c d e f L → NLe i L → Cell c d i u → Cell e f i v → NLt v (u+1)

def cleanDyckNested (p:DyckWord) : Prop := p≠cleanDyckZero ∧ ∀ ⦃i:Nat⦄,0<i → i<p.toList.length → dyckDown p.toList i<dyckUp p.toList i

theorem dyckNestedCount (p:DyckWord) (i:Nat) (hi:i≤p.toList.length) (s:DyckStep) :
    ((cleanDyckNest p).toList.take (i+1)).count s=(p.toList.take i).count s+dyckFlag s U := by
  change (U::(p.toList++[D]).take i).count s=_
  rw [dyckCountCons,dyckTakeApp,dyckCountAppend,subZero hi]
  rfl

theorem dyckNestedValue (app:AppendLaw) (off:DyckOffsetLaw) (law:DyckNestedLaw) (p:DyckWord) : cleanDyckNested (cleanDyckNest p) := by
  constructor
  · exact dyckNestNeZeroValue app off p
  · intro i hi hL
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ i =>
      have hl:(cleanDyckNest p).toList.length=(p.toList.length+1)+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
      have ik:i≤p.toList.length := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (Nat.lt (i+1)) hl) hL))
      change ((cleanDyckNest p).toList.take (i+1)).count D < ((cleanDyckNest p).toList.take (i+1)).count U
      rw [dyckNestedCount p i ik D,dyckNestedCount p i ik U]
      change dyckDown p.toList i < dyckUp p.toList i+1
      apply Decidable.byContradiction; intro bad
      apply dyckWordWitness app p
      intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
      have leI: NLe i p.toList.length := (nLeIff _ _).mpr ik
      exact bad ((nLtIff _ _).mp (law c d e f _ i _ _ pfx leI (ups i leI) (downs i leI)))
end Peanlib.ScopeListSum
