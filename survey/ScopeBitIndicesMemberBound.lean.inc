namespace Peanlib.ScopeListSum

theorem memberHornerBoundValue (app : AppendLaw) (claim : DigitValueBoundLaw) (b : Nat) (bp : 0<b)
    (l : List Nat) (x : Nat) (hx : x∈l) : x≤hornerNat b l := by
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
  exact bad (Eq.mp (congrArg (Nat.le x) (hornerScanEnd b l)) p)

theorem hornerOneSum (l : List Nat) : hornerNat 1 l=sumNat l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x+1*hornerNat 1 l=x+sumNat l
    exact congrArg (x+·) ((Nat.one_mul _).trans ih)

theorem bitWeightMem {l : List Nat} {x : Nat} (h:x∈l) : Nat.pow 2 x∈bitWeights l := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail (Nat.pow 2 y) ih

theorem memberBitPowerValue (app : AppendLaw) (trace : ReverseQuotientLaw) (unary : UnaryDigitLaw)
    (zeroLaw : ZeroDigitLaw) (scale : SumScaleTwoLaw) (member : DigitValueBoundLaw)
    (a n : Nat) (h : a∈cleanBitIndices n) : Nat.pow 2 a≤n := by
  let l := bitWeights (cleanBitIndices n)
  have sumEq : sumNat l=n := (binaryWeightsHorner app scale n).trans (inverseValue app trace unary zeroLaw 2 n)
  have p : Nat.pow 2 a≤hornerNat 1 l := memberHornerBoundValue app member 1 (Nat.zero_lt_succ _) l _ (bitWeightMem h)
  exact Eq.mp (congrArg (Nat.le (Nat.pow 2 a)) ((hornerOneSum l).trans sumEq)) p

abbrev BitPowerGraph (n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1)
    (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*2)) (Cell a c n x))

abbrev BinaryPowerStrictLaw := ∀ n x : Nat, BitPowerGraph n x → NLt n x

theorem bitPowerGraph (app : AppendLaw) (n : Nat) : BitPowerGraph n (Nat.pow 2 n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow 2 i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*2) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*2)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

end Peanlib.ScopeListSum
