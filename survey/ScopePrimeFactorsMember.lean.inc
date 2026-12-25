namespace Peanlib.ScopeListSum

abbrev ProductInputStep (a b c d l : Nat) := ∀ i x y, NLt i l → Cell a b i x → Cell c d i y →
    Cell a b (i+1) (y*x)

abbrev ProductMemberDvdLaw := ∀ a b c d l z : Nat, Cell a b 0 1 → Cell a b l z →
    ProductInputStep a b c d l → ∀ i y, NLt i l → Cell c d i y → DvdGraphPA y z

theorem productInputLaw (a b c d : Nat) (l : List Nat)
    (tf : Table a b (l.length+1) (foldScan (fun x y=>y*x) l.reverse 1))
    (tg : Table c d (l.length+1) (readNat l.reverse)) :
    ProductInputStep a b c d l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  exact tf (i+1) fresh

theorem memberProductDvdValue (app : AppendLaw) (claim : ProductMemberDvdLaw)
    (l : List Nat) (x : Nat) (hx : x∈l) : x∣prodNat l := by
  let : Decidable (x∣prodNat l) := cleanDvdDec x (prodNat l)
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
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have cell : Cell d e i x := Eq.mp (congrArg (Cell d e i) er) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have p := claim a c d e l.length (f l.length) (firstCell tf) (lastCell tf)
    (productInputLaw a c d e l tf tg) i x ((nLtIff _ _).mpr hi) cell
  apply p
  intro q eq
  exact bad ⟨q, (revScanEnd (fun x y=>y*x) l 1).symm.trans eq.symm⟩

theorem factorMemberNonzero {n p : Nat} (h : p∈cleanPrimeFactorsList n) : n≠0 := by
  intro e
  cases e
  rw [cleanFactorsZero] at h
  cases h

theorem factorMemberDvdValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    {n p : Nat} (h : p∈cleanPrimeFactorsList n) : p∣n :=
  Eq.mp (congrArg (fun x=>p∣x) (cleanFactorsProductValue app product n (factorMemberNonzero h)))
    (memberProductDvdValue app member (cleanPrimeFactorsList n) p h)

abbrev DvdMemberLeLaw := ∀ p n : Nat, DvdGraphPA p n → n≠0 → NLe p n

end Peanlib.ScopeListSum
