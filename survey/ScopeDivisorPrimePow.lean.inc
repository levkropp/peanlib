namespace Peanlib.ScopeListSum

abbrev DivPrimeGraph (p : Nat) := NPair (NLt 1 p) (∀ d : Nat,DvdGraphPA d p→d≠1→d=p)
abbrev DivPrimePowLaw := ∀ p : Nat, DivPrimeGraph p→∀ k n d : Nat,PowerGraphPA p k n→DvdGraphPA d n→
    NEx (fun j=>NPair (NLe j k) (PowerGraphPA p j d))
abbrev DivPowerDvdLaw := ∀ p k m x y : Nat,NLe k m→PowerGraphPA p k x→PowerGraphPA p m y→DvdGraphPA x y
abbrev DivPowerStrictLaw := ∀ p k m x y : Nat,NLt 1 p→NLt k m→PowerGraphPA p k x→PowerGraphPA p m y→NLt x y
abbrev DivPowerMulLaw := ∀ p n x : Nat,PowerGraphPA p n x→∀ m y : Nat,PowerGraphPA x m y→PowerGraphPA p (n*m) y
abbrev CleanNatPrime := Peanlib.MathlibView.prime

theorem divPrimeGraphValue (p : Nat) (hp:CleanNatPrime p) : DivPrimeGraph p :=
  (Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp)

def boundedDivisorEx (P : Nat→Prop) (d : ∀ p,Decidable (P p)) : (n : Nat)→Decidable (∃ p : Nat,p<n ∧ P p)
  | 0 => isFalse (fun ⟨p,h,_⟩=>Nat.not_lt_zero p h)
  | k+1 =>
    match d k,boundedDivisorEx P d k with
    | isTrue h,_ => isTrue ⟨k,Nat.lt_succ_self _,h⟩
    | _,isTrue h => isTrue (by obtain ⟨p,lt,hp⟩ := h; exact ⟨p,Nat.lt_trans lt (Nat.lt_succ_self _),hp⟩)
    | isFalse no,isFalse prev => isFalse (by
        rintro ⟨p,lt,hp⟩
        by_cases e:p=k
        · exact no (Eq.mp (congrArg P e) hp)
        · exact prev ⟨p,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e,hp⟩)

theorem divisorPrimePowExponent (app : AppendLaw) (law : DivPrimePowLaw)
    (p k d : Nat) (hp:CleanNatPrime p) (h:d∣Nat.pow p k) :
    ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  have bounded : ∃ j : Nat,j<k+1 ∧ d=Nat.pow p j := by
    let : Decidable (∃ j : Nat,j<k+1 ∧ d=Nat.pow p j) := boundedDivisorEx (fun j=>d=Nat.pow p j) (fun j=>Nat.decEq _ _) (k+1)
    apply Decidable.byContradiction
    intro bad
    apply law p (divPrimeGraphValue p hp) k (Nat.pow p k) d (powGraphPA app p k) (divisorDvdGraph h)
    intro j parts
    apply parts
    intro le pow
    exact bad ⟨j,Nat.lt_succ_of_le ((nLeIff _ _).mp le),powerGraphValue p j d pow⟩
  obtain ⟨j,hj,e⟩ := bounded
  exact ⟨j,Nat.le_of_lt_succ hj,e⟩

theorem divisorPowerPos (app : AppendLaw) (law : SigmaPowerPosLaw) (p k : Nat) (hp:CleanNatPrime p) :
    0<Nat.pow p k :=
  (nLtIff _ _).mp (law p ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) (Peanlib.MathlibView.lower p hp))) k _ (powGraphPA app p k))

theorem divisorPowerDvd (app : AppendLaw) (law : DivPowerDvdLaw) (p j k : Nat) (h:j≤k) : Nat.pow p j∣Nat.pow p k :=
  divisorDvdValue (law p j k _ _ ((nLeIff _ _).mpr h) (powGraphPA app p j) (powGraphPA app p k))

theorem divisorPowerStrict (app : AppendLaw) (law : DivPowerStrictLaw) (p j k : Nat) (hp:CleanNatPrime p) (h:j<k) :
    Nat.pow p j<Nat.pow p k :=
  (nLtIff _ _).mp (law p j k _ _ ((nLtIff _ _).mpr (Peanlib.MathlibView.lower p hp)) ((nLtIff _ _).mpr h) (powGraphPA app p j) (powGraphPA app p k))

theorem divisorPrimePowMem (app : AppendLaw) (bounds : DivScalarBoundsLaw) (powerLaw : DivPrimePowLaw)
    (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw)
    (p k d : Nat) (hp:CleanNatPrime p) :
    d∈divisorNatList (Nat.pow p k) ↔ ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    exact divisorPrimePowExponent app powerLaw p k d hp (divNatPosBound h).2.2
  · intro h
    obtain ⟨j,hj,e⟩ := h
    exact divScalarBackward bounds (Nat.pow p k) d (Eq.mpr (congrArg (fun t=>t∣Nat.pow p k) e) (divisorPowerDvd app dvdLaw p j k hj))
      (Nat.ne_of_gt (divisorPowerPos app posLaw p k hp))

theorem properPrimePowMem (app : AppendLaw) (bounds : DivScalarBoundsLaw) (powerLaw : DivPrimePowLaw)
    (dvdLaw : DivPowerDvdLaw) (strictLaw : DivPowerStrictLaw)
    (p k d : Nat) (hp:CleanNatPrime p) :
    d∈properDivisorNatList (Nat.pow p k) ↔ ∃ j : Nat,j<k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    have mem := properScalarForward (Nat.pow p k) d h
    obtain ⟨j,hj,e⟩ := divisorPrimePowExponent app powerLaw p k d hp mem.1
    have ne : j≠k := fun eq=>Nat.ne_of_lt mem.2 (e.trans (congrArg (Nat.pow p) eq))
    exact ⟨j,Nat.lt_of_le_of_ne hj ne,e⟩
  · intro ⟨j,hj,e⟩
    exact properScalarBackward bounds _ _ (Eq.mpr (congrArg (fun v=>v∣Nat.pow p k) e) (divisorPowerDvd app dvdLaw p j k (Nat.le_of_lt hj)))
      (Eq.mpr (congrArg (fun v=>v<Nat.pow p k) e) (divisorPowerStrict app strictLaw p j k hp hj))

theorem divNatFilterPairwise (n : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    (divNatFilter n l).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true h]
      exact List.Pairwise.cons (fun x hx=>rel x ((divNatFilterMem n l x).mp hx).1) ih
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false h]
      exact ih

theorem cleanRangeLoopAppend (k : Nat) (l : List Nat) :
    List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e := divisorRangeSnoc 0 k
    have eq := e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((pairAppendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) eq.symm))

theorem cleanAppendNilNat (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeRange' (k : Nat) : List.range k=List.range' 0 k :=
  (cleanRangeLoopAppend k []).trans (cleanAppendNilNat _)

theorem cleanRangeMem (k d : Nat) : d∈List.range k ↔ d<k := by
  rw [cleanRangeRange']
  constructor
  · intro h
    exact Eq.mp (congrArg (Nat.lt d) (Nat.zero_add k)) ((divisorRangeMem 0 k d).mp h).2
  · intro h
    exact (divisorRangeMem 0 k d).mpr ⟨Nat.zero_le _,Eq.mpr (congrArg (Nat.lt d) (Nat.zero_add k)) h⟩

theorem powerRangeMem (p k d : Nat) :
    d∈(List.range (k+1)).map (fun j=>Nat.pow p j) ↔ ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := sigmaMapOrigin (Nat.pow p) (List.range (k+1)) h
    exact ⟨j,Nat.le_of_lt_succ ((cleanRangeMem (k+1) j).mp hj),e⟩
  · intro ⟨j,hj,e⟩
    exact Eq.mpr (congrArg (fun t=>t∈(List.range (k+1)).map (Nat.pow p)) e)
      (sigmaMapMember (Nat.pow p) ((cleanRangeMem (k+1) j).mpr (Nat.lt_succ_of_le hj)))

theorem ascendingNatExt (l r : List Nat) (hl : l.Pairwise (·<·)) (hr : r.Pairwise (·<·))
    (h : ∀ p,p∈l↔p∈r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have e := (h b).mpr (List.Mem.head _); cases e)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have e := (h a).mp (List.Mem.head _); cases e)
    | cons b r =>
      have la := pairwiseConsData hl
      have rb := pairwiseConsData hr
      have ab := (h a).mp (List.Mem.head _)
      have ba := (h b).mpr (List.Mem.head _)
      have e : a=b := by
        apply Decidable.byContradiction
        intro ne
        have al : a∈r := (genericConsCases ab).elim (fun e=>False.elim (ne e)) id
        have bl : b∈l := (genericConsCases ba).elim (fun e=>False.elim (ne e.symm)) id
        exact Nat.not_lt_of_ge (Nat.le_of_lt (rb.1 a al)) (la.1 b bl)
      subst b
      apply congrArg (List.cons a)
      apply ih r la.2 rb.2
      intro p
      constructor
      · intro hp
        have hm := (h p).mp (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (la.1 p hp) e.symm)
        | inr ht => exact ht
      · intro hp
        have hm := (h p).mpr (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (rb.1 p hp) e.symm)
        | inr ht => exact ht

theorem divisorPrimePowListEq (app : AppendLaw) (bounds : DivScalarBoundsLaw) (indexOrder : DivPairStrictLaw)
    (powerLaw : DivPrimePowLaw) (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw) (strictLaw : DivPowerStrictLaw)
    (p k : Nat) (hp:CleanNatPrime p) :
    divisorNatList (Nat.pow p k)=(List.range (k+1)).map (Nat.pow p) := by
  apply ascendingNatExt
  · exact divNatFilterPairwise _ _ (divisorRangeStrict indexOrder 1 (Nat.pow p k))
  · apply pairwiseMapValue (R:=fun a b : Nat=>a<b) (Nat.pow p)
    have h : (List.range (k+1)).Pairwise (·<·) :=
      Eq.mpr (congrArg (List.Pairwise (·<·)) (cleanRangeRange' (k+1))) (divisorRangeStrict indexOrder 0 (k+1))
    exact pairwiseOnMembers h (fun a b _ _ h=>divisorPowerStrict app strictLaw p a b hp h)
  · intro d
    exact (divisorPrimePowMem app bounds powerLaw posLaw dvdLaw p k d hp).trans (powerRangeMem p k d).symm

theorem divisorPowerMulValue (app : AppendLaw) (law : DivPowerMulLaw) (p j k : Nat) :
    Nat.pow (Nat.pow p j) k=Nat.pow p (j*k) :=
  powerGraphValue p (j*k) _ (law p j _ (powGraphPA app p j) k _ (powGraphPA app (Nat.pow p j) k))

theorem divisorPowerMapCompose (app : AppendLaw) (law : DivPowerMulLaw) (p k : Nat) (l : List Nat) :
    (l.map (Nat.pow p)).map (fun d=>Nat.pow d k)=l.map (fun j=>Nat.pow p (j*k)) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg₂ List.cons (divisorPowerMulValue app law p j k) ih

theorem divisorSigmaPrimePow (app : AppendLaw) (bounds : DivScalarBoundsLaw) (indexOrder : DivPairStrictLaw)
    (powerLaw : DivPrimePowLaw) (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw)
    (strictLaw : DivPowerStrictLaw) (mulLaw : DivPowerMulLaw) (k p i : Nat) (hp:CleanNatPrime p) :
    divisorSigma k (Nat.pow p i)=sumNat ((List.range (i+1)).map (fun j=>Nat.pow p (j*k))) :=
  (congrArg (fun l : List Nat=>sumNat (l.map (fun d=>Nat.pow d k))) (divisorPrimePowListEq app bounds indexOrder powerLaw posLaw dvdLaw strictLaw p i hp)).trans
    (congrArg sumNat (divisorPowerMapCompose app mulLaw p k (List.range (i+1))))

end Peanlib.ScopeListSum

