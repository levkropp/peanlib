namespace Peanlib.ScopeListSum

abbrev HornerInputStep (b a c d e l : Nat) := ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    Cell a c (i+1) (y+b*x)

abbrev DigitValueBoundLaw := ∀ a c d e l b z : Nat, NLt 0 b → Cell a c 0 0 → Cell a c l z →
    HornerInputStep b a c d e l → ∀ i y, NLt i l → Cell d e i y → NLe y z

theorem hornerInputLaw (b a c d e : Nat) (l : List Nat)
    (tf : Table a c (l.length+1) (hornerScan b l 0))
    (tg : Table d e (l.length+1) (readNat l.reverse)) :
    HornerInputStep b a c d e l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  exact tf (i+1) fresh

theorem zeroDigitsValue (app : AppendLaw) (claim : DigitValueBoundLaw) (b : Nat) (bp : 0<b)
    (l : List Nat) (h : hornerNat b l=0) (x : Nat) (hx : x∈l) : x=0 := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨j,hj,ej⟩ := indexOfMem hx
  let i := l.length-(j+1)
  have sum := addSub hj
  have eij : i+j+1=l.length := (Nat.add_succ i j).symm.trans ((Nat.add_comm i (j+1)).trans sum)
  have hi : i<l.length := by
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ j) i
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm i (j+1)).trans sum))
  have er : readNat l.reverse i=x := (readReverseIndex l i j eij).trans ej
  let f := hornerScan b l 0
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have cell : Cell d e i x := Eq.mp (congrArg (Cell d e i) er) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have p := (nLeIff _ _).mp (claim a c d e l.length b (f l.length) ((nLtIff _ _).mpr bp)
    (firstCell tf) (lastCell tf) (hornerInputLaw b a c d e l tf tg) i x ((nLtIff _ _).mpr hi) cell)
  have pe : f l.length=0 := (hornerScanEnd b l).trans h
  exact bad (Nat.le_antisymm (Eq.mp (congrArg (Nat.le x) pe) p) (Nat.zero_le x))

abbrev DigitAddLaw := ∀ b x y q r : Nat, NLt x b →
    QGraphPA (x+b*y) b q → RGraphPA (x+b*y) b r → NPair (q=y) (r=x)

theorem digitAddValue (claim : DigitAddLaw) (b : Nat) (hb : 1<b) (x y : Nat) (hx : x<b) (hxy : x≠0 ∨ y≠0) :
    cleanDigits b (x+b*y)=x::cleanDigits b y := by
  let n := x+b*y
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
  have hn : 0<n := by
    cases hxy with
    | inl h => exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _)
    | inr h => exact Nat.lt_of_lt_of_le (Nat.mul_pos bp (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
  have p : n/b=y ∧ n%b=x := by
    apply Decidable.byContradiction
    intro bad
    apply claim b x y (n/b) (n%b) ((nLtIff _ _).mpr hx) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb hn).trans (congrArg₂ List.cons p.2 (congrArg (cleanDigits b) p.1))

theorem lastMemClean (l : List Nat) (h : l≠[]) : l.getLast h∈l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons x l ih =>
    cases l with
    | nil => exact List.Mem.head _
    | cons y l => exact List.Mem.tail x (ih (fun e=>by cases e))

theorem digitsOfHornerValue (app : AppendLaw) (zeroLaw : DigitValueBoundLaw) (addLaw : DigitAddLaw)
    (b : Nat) (hb : 1<b) (l : List Nat) (hl : ∀ x∈l,x<b) (last : ∀ h:l≠[],l.getLast h≠0) :
    cleanDigits b (hornerNat b l)=l := by
  induction l with
  | nil => exact cleanDigitsZero b
  | cons x l ih =>
    have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
    have lastTail : ∀ h:l≠[],l.getLast h≠0 := by
      intro h
      cases l with
      | nil => exact False.elim (h rfl)
      | cons y l => exact last (fun e=>by cases e)
    have tailBound : ∀ y∈l,y<b := fun y hy=>hl y (List.Mem.tail x hy)
    have nonzero : x≠0 ∨ hornerNat b l≠0 := by
      cases l with
      | nil => exact Or.inl (last (fun e=>by cases e))
      | cons y l =>
        apply Or.inr
        intro hz
        have ne : y::l≠[] := fun e=>by cases e
        have z := zeroDigitsValue app zeroLaw b bp (y::l) hz ((y::l).getLast ne) (lastMemClean (y::l) ne)
        exact lastTail ne z
    exact (digitAddValue addLaw b hb x _ (hl x (List.Mem.head _)) nonzero).trans (congrArg (List.cons x) (ih tailBound lastTail))

end Peanlib.ScopeListSum
