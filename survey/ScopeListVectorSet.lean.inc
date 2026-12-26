namespace Peanlib.ScopeListSum
universe u
theorem rotSetLen {α:Type u} (l:List α) (i:Nat) (a:α) : (l.set i a).length=l.length := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i)
def vecSet {α:Type u} {n:Nat} (v:Vect α n) (i:Fin n) (a:α) : Vect α n :=
  ⟨v.val.set i.val a,(rotSetLen _ _ _).trans v.property⟩
theorem rotSetSame {α:Type u} (l:List α) (i:Nat) (a:α) (h:i<l.length) :
    (l.set i a).rotGetOpt i=some a := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)
theorem rotSetOther {α:Type u} (l:List α) (i j:Nat) (a:α) (h:i≠j) :
    (l.set i a).rotGetOpt j=l.rotGetOpt j := by
  induction l generalizing i j with
  | nil=>cases i <;> cases j <;> rfl
  | cons b l ih=>
    cases i <;> cases j
    · exact False.elim (h rfl)
    · rfl
    · rfl
    · exact ih _ _ (fun e=>h (congrArg Nat.succ e))
theorem vecSetSame {α:Type u} {n:Nat} (len:VecLenUnique) (v:Vect α n) (i:Fin n) (a:α) :
    (vecSet v i a).get i=a := by
  apply Option.some.inj
  rw [←vecOptChecked len (vecSet v i a) i.val i.isLt]
  exact rotSetSame v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)
theorem vecSetOther {α:Type u} {n:Nat} (len:VecLenUnique) (v:Vect α n) (i j:Fin n) (h:i≠j) (a:α) :
    (vecSet v i a).get j=v.get j := by
  apply Option.some.inj
  rw [←vecOptChecked len (vecSet v i a) j.val j.isLt,←vecOptChecked len v j.val j.isLt]
  exact rotSetOther v.val i.val j.val a (fun e=>h (Fin.eq_of_val_eq e))
def vecFinDecide {n:Nat} (i j:Fin n) : Decidable (i=j) :=
  match Nat.decEq i.val j.val with
  | isTrue h=>isTrue (Fin.eq_of_val_eq h)
  | isFalse h=>isFalse (fun e=>h (congrArg Fin.val e))
theorem vecSetIf {α:Type u} {n:Nat} (len:VecLenUnique) (v:Vect α n) (i j:Fin n) (a:α) :
    (vecSet v i a).get j=@ite α (i=j) (vecFinDecide i j) a (v.get j) := by
  by_cases h:i=j
  · rw [if_pos h]
    subst j
    exact vecSetSame len v i a
  · rw [if_neg h]
    exact vecSetOther len v i j h a
theorem vecSetListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) (i:Fin n) (a:α) :
    (vecSet v i a).toList=v.toList.set i.val a := by
  apply rotExtOpt
  intro j
  by_cases hj:j<n
  · by_cases hij:i.val=j
    · have e:i=⟨j,hj⟩:=Fin.eq_of_val_eq hij
      change (vecSet v i a).val.rotGetOpt j=(v.val.set i.val a).rotGetOpt j
      calc
        _=some ((vecSet v i a).get ⟨j,hj⟩):=vecOptChecked len _ j hj
        _=some a:=congrArg some (e ▸ vecSetSame len v i a)
        _=(v.val.set i.val a).rotGetOpt j:=by rw [←hij];exact (rotSetSame v.val i.val a ((vecLenValue len v).symm ▸ i.isLt)).symm
    · change (vecSet v i a).val.rotGetOpt j=(v.val.set i.val a).rotGetOpt j
      rw [vecOptChecked len _ j hj,vecSetOther len v i ⟨j,hj⟩ (fun e=>hij (congrArg Fin.val e)) a,←vecOptChecked len v j hj]
      exact (rotSetOther v.val i.val j a hij).symm
  · have hh:n≤j:=(nLeIff _ _).mp (outside n j (fun e=>hj ((nLtIff _ _).mp e)))
    have he:(vecSet v i a).val.length≤j:=(vecLenValue len _).symm ▸ hh
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
end Peanlib.ScopeListSum
