namespace Peanlib.ScopeListSum

theorem pentSubNonNeg (a b:Nat) : Int.NonNeg (Int.subNatNat b a) ↔ a≤b := by
  constructor
  · intro h
    by_cases hb:a≤b
    · exact hb
    · have lt:b<a := Nat.lt_of_not_ge hb
      obtain ⟨k,e⟩:=Nat.le.dest lt
      have e2:b+(k+1)=a := by rw [Nat.add_succ,←Nat.succ_add]; exact e
      have he:a-b=k+1 := (readSub e2).symm
      unfold Int.subNatNat at h
      rw [he] at h
      cases h
  · intro h
    unfold Int.subNatNat
    rw [subZero h]
    exact Int.NonNeg.mk _

theorem pentIntLeNat (a b:Nat) : (Int.ofNat a≤Int.ofNat b) ↔ a≤b := by
  cases a with
  | zero=>exact ⟨fun _=>Nat.zero_le _,fun _=>Int.NonNeg.mk _⟩
  | succ a=>exact pentSubNonNeg (a+1) b

theorem pentIntLtNat (a b:Nat) : (Int.ofNat a<Int.ofNat b) ↔ a<b := pentIntLeNat (a+1) b

theorem pentIntLeNeg (a b:Nat) : (Int.negSucc a≤Int.negSucc b) ↔ b≤a := by
  change Int.NonNeg (Int.subNatNat (a+1) (b+1)) ↔ b≤a
  constructor
  · intro h; exact Nat.le_of_succ_le_succ ((pentIntLeNat (b+1) (a+1)).mp h)
  · intro h; exact (pentIntLeNat (b+1) (a+1)).mpr (Nat.succ_le_succ h)

theorem pentNatNotLeNeg (a b:Nat) : ¬(Int.ofNat a≤Int.negSucc b) := by
  intro h
  cases a with
  | zero=>change Int.NonNeg (Int.negSucc b) at h; cases h
  | succ a=>change Int.NonNeg (Int.negSucc (b+a+1)) at h; cases h

theorem pentIntLtNeg (a b:Nat) (h:Int.negSucc a<Int.negSucc b) : b<a := by
  cases a with
  | zero=>exact False.elim (pentNatNotLeNeg 0 b h)
  | succ a=>exact Nat.succ_le_succ ((pentIntLeNeg a b).mp h)

theorem pentIntNatNotLtNeg (a b:Nat) : ¬(Int.ofNat a<Int.negSucc b) := pentNatNotLeNeg (a+1) b

theorem pentNonnegPos (a:Nat) : (0:Int)≤Int.ofNat a := (pentIntLeNat 0 a).mpr (Nat.zero_le _)

theorem pentPosPositiveValue (pl:PentPosDivision) (law:PentPosPositive) (t:Nat) : 0<cleanPentagonal (Int.ofNat (t+1)) := (nLtIff _ _).mp (law t _ (pentPosGraph pl t))

theorem pentNegPositiveValue (ml:PentNegDivision) (law:PentNegPositive) (t:Nat) : 0<cleanPentagonal (Int.negSucc t) := (nLtIff _ _).mp (law t _ (pentNegGraph ml t))

theorem pentPosStrictValue (pl:PentPosDivision) (law:PentPosStrict) (t u:Nat) (h:t<u) : cleanPentagonal (Int.ofNat (t+1))<cleanPentagonal (Int.ofNat (u+1)) := (nLtIff _ _).mp (law t u _ _ ((nLtIff _ _).mpr h) (pentPosGraph pl t) (pentPosGraph pl u))

theorem pentNegStrictValue (ml:PentNegDivision) (law:PentNegStrict) (t u:Nat) (h:t<u) : cleanPentagonal (Int.negSucc t)<cleanPentagonal (Int.negSucc u) := (nLtIff _ _).mp (law t u _ _ ((nLtIff _ _).mpr h) (pentNegGraph ml t) (pentNegGraph ml u))

theorem pentIndexEq (f:Nat→Nat) (strict:∀ t u,t<u→f t<f u) (t u:Nat) (h:f t=f u) : t=u := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt; intro e
    exact Nat.not_lt_of_ge (Nat.le_of_eq h) (strict u t e)
  · apply Nat.le_of_not_gt; intro e
    exact Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (strict t u e)

theorem pentInjectiveValue (pl:PentPosDivision) (ml:PentNegDivision) (ps:PentPosStrict) (ms:PentNegStrict) (pp:PentPosPositive) (mp:PentNegPositive) (dj:PentDisjoint) (a b:Int) (h:cleanPentagonal a=cleanPentagonal b) : a=b := by
  cases a with
  | ofNat a=>
    cases a with
    | zero=>
      cases b with
      | ofNat b=>cases b with | zero=>rfl | succ b=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (pentPosPositiveValue pl pp b))
      | negSucc b=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (pentNegPositiveValue ml mp b))
    | succ a=>
      cases b with
      | ofNat b=>
        cases b with
        | zero=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h) (pentPosPositiveValue pl pp a))
        | succ b=>exact congrArg (fun i=>Int.ofNat (i+1)) (pentIndexEq (fun i=>cleanPentagonal (Int.ofNat (i+1))) (pentPosStrictValue pl ps) a b h)
      | negSucc b=>exact False.elim (dj a b _ _ (pentPosGraph pl a) (pentNegGraph ml b) h)
  | negSucc a=>
    cases b with
    | ofNat b=>
      cases b with
      | zero=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h) (pentNegPositiveValue ml mp a))
      | succ b=>exact False.elim (dj b a _ _ (pentPosGraph pl b) (pentNegGraph ml a) h.symm)
    | negSucc b=>exact congrArg Int.negSucc (pentIndexEq (fun i=>cleanPentagonal (Int.negSucc i)) (pentNegStrictValue ml ms) a b h)

theorem pentLtNegValue (pl:PentPosDivision) (ml:PentNegDivision) (law:PentPosNeg) (k:Int) (h:0<k) : cleanPentagonal k<cleanPentagonal (-k) := by
  cases k with
  | negSucc t=>exact False.elim (pentIntNatNotLtNeg 0 t h)
  | ofNat n=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ ((pentIntLtNat 0 0).mp h))
    | succ t=>exact (nLtIff _ _).mp (law t _ _ (pentPosGraph pl t) (pentNegGraph ml t))

theorem pentNegLtNextValue (pl:PentPosDivision) (ml:PentNegDivision) (pp:PentPosPositive) (law:PentNegNext) (k:Int) (h:0≤k) : cleanPentagonal (-k)<cleanPentagonal (k+1) := by
  cases k with
  | negSucc t=>exact False.elim (pentNatNotLeNeg 0 t h)
  | ofNat n=>
    cases n with
    | zero=>exact pentPosPositiveValue pl pp 0
    | succ t=>exact (nLtIff _ _).mp (law t _ _ (pentNegGraph ml t) (pentPosGraph pl (t+1)))

theorem pentMonoValue (pl:PentPosDivision) (pp:PentPosPositive) (ps:PentPosStrict) (a b:Int) (ha:0≤a) (hb:0≤b) (h:a<b) : cleanPentagonal a<cleanPentagonal b := by
  cases a with
  | negSucc a=>exact False.elim (pentNatNotLeNeg 0 a ha)
  | ofNat a=>
    cases b with
    | negSucc b=>exact False.elim (pentNatNotLeNeg 0 b hb)
    | ofNat b=>
      have hab: a<b := (pentIntLtNat a b).mp h
      cases a with
      | zero=>cases b with | zero=>exact False.elim (Nat.not_lt_zero _ hab) | succ b=>exact pentPosPositiveValue pl pp b
      | succ a=>cases b with | zero=>exact False.elim (Nat.not_lt_zero _ hab) | succ b=>exact pentPosStrictValue pl ps a b (Nat.lt_of_succ_lt_succ hab)

theorem pentAntiValue (ml:PentNegDivision) (mp:PentNegPositive) (ms:PentNegStrict) (a b:Int) (ha:a≤0) (hb:b≤0) (h:a<b) : cleanPentagonal b<cleanPentagonal a := by
  cases a with
  | ofNat a=>
    have e:a=0 := Nat.le_antisymm ((pentIntLeNat a 0).mp ha) (Nat.zero_le _)
    cases e
    cases b with
    | ofNat b=>
      have e:b=0 := Nat.le_antisymm ((pentIntLeNat b 0).mp hb) (Nat.zero_le _)
      cases e
      exact False.elim (Nat.not_lt_zero _ ((pentIntLtNat 0 0).mp h))
    | negSucc b=>exact False.elim (pentIntNatNotLtNeg 0 b h)
  | negSucc a=>
    cases b with
    | ofNat b=>
      have e:b=0 := Nat.le_antisymm ((pentIntLeNat b 0).mp hb) (Nat.zero_le _)
      cases e
      exact pentNegPositiveValue ml mp a
    | negSucc b=>exact pentNegStrictValue ml ms b a (pentIntLtNeg a b h)
end Peanlib.ScopeListSum
