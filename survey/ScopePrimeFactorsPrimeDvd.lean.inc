namespace Peanlib.ScopeListSum

abbrev DvdLeastPrimeLaw := ∀ n p : Nat, LeastFactorPA n p → PrimePA p

theorem primePAFromValue (p : Nat) (hp : factorPrime p) : PrimePA p := by
  intro reject
  apply reject ((nLtIff _ _).mpr (factorPrimeLower p hp))
  intro d dvd nd1
  apply Decidable.byContradiction
  intro bad
  apply dvd
  intro q e
  cases hp.isUnit_or_isUnit e.symm with
  | inl u => exact nd1 ((factorUnitOne d).mp u)
  | inr u =>
    have q1 := (factorUnitOne q).mp u
    exact bad (((congrArg (d*·) q1).trans (Nat.mul_one d)).symm.trans e)

theorem factorPrimeAtMember (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) {n p : Nat} (h:p∈cleanPrimeFactorsList n) :
    factorPrime p := by
  obtain ⟨i,hi,e⟩ := indexOfMem h
  have eq := e.symm.trans (factorDigit n i hi)
  exact Eq.mpr (congrArg factorPrime eq) (primePAValue _ (leastPrime _ _ (minFacLeastValue base evenLaw advance terminal _ (factorScanLive n i hi))))

abbrev PrimeRows (a b n : Nat) := ∀ i x, NLt i n → Cell a b i x → PrimePA x

theorem factorPrimeReverseRows (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (n a b : Nat)
    (tf : Table a b ((cleanPrimeFactorsList n).length+1) (readNat (cleanPrimeFactorsList n).reverse)) :
    PrimeRows a b (cleanPrimeFactorsList n).length := by
  intro i x hi hx
  let l := cleanPrimeFactorsList n
  have il := (nLtIff _ _).mp hi
  have e := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  let j := l.length-(i+1)
  have jlive : j<l.length := by
    have sum := addSub il
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) j
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm j (i+1)).trans sum))
  have ev := e.trans ((readRevSub l i il).trans (factorDigit n j jlive))
  exact Eq.mpr (congrArg PrimePA ev) (leastPrime (factorScan n j) _ (minFacLeastValue base evenLaw advance terminal _ (factorScanLive n j jlive)))

abbrev PrimeDivisorOccurrenceLaw := ∀ a b c d n p z : Nat, PrimePA p → Cell a b 0 1 → Cell a b n z →
    DvdGraphPA p z → ProductInputStep a b c d n → PrimeRows c d n →
    NEx fun i=>NPair (NLt i n) (Cell c d i p)

def factorsMemDec (x : Nat) (l : List Nat) : Decidable (x∈l) :=
  match l with
  | [] => isFalse (fun h=>by cases h)
  | y::l =>
    if e : x=y then isTrue (Eq.mpr (congrArg (fun t=>t∈y::l) e) (List.Mem.head l))
    else
      match factorsMemDec x l with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun m=>by cases m with
                             | head => exact e rfl
                             | tail _ m => exact h m)

theorem factorPrimeDvdMemberValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) {n p : Nat}
    (hn : n≠0) (hp : factorPrime p) (hdvd : p∣n) : p∈cleanPrimeFactorsList n := by
  let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p (cleanPrimeFactorsList n)
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have e : f l.length=n := (revScanEnd (fun x y=>y*x) l 1).trans (cleanFactorsProductValue app product n hn)
  have dp : DvdGraphPA p (f l.length) := Eq.mpr (congrArg (DvdGraphPA p) e) (dvdGraphPA hdvd)
  apply occurs a b c d l.length p (f l.length) (primePAFromValue p hp) (firstCell tf) (lastCell tf) dp
    (productInputLaw a b c d l tf tg) (factorPrimeReverseRows base evenLaw advance terminal leastPrime n c d tg)
  intro i reject
  apply reject
  intro live cell
  have il := (nLtIff _ _).mp live
  have e := cellUnique cell (tg i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact bad (Eq.mpr (congrArg (fun x=>x∈l) e) (readReverseMem l i il))

end Peanlib.ScopeListSum
