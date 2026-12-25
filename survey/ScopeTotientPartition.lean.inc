namespace Peanlib.ScopeListSum

abbrev PartSumStep (a b c d L : Nat) := ∀ i x y : Nat,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y)
abbrev PartItemChange (a b c d L j : Nat) := ∀ i x y : Nat,NLt i L→Cell a b i x→Cell c d i y→
  NPair (i=j→y=x+1) (i≠j→y=x)
abbrev HitWitness (X Y : Nat) := NEx fun a=>NEx fun b=>NEx fun c=>NEx fun d=>NEx fun e=>NEx fun f=>NEx fun g=>NEx fun h=>
  NEx fun L=>NEx fun j=>NPair (Cell a b 0 0) (NPair (Cell c d 0 0) (NPair (Cell a b L X) (NPair (Cell c d L Y)
    (NPair (NLt j L) (NPair (PartSumStep a b e f L) (NPair (PartSumStep c d g h L) (PartItemChange e f g h L j)))))))
abbrev PartitionTotalLaw := ∀ A B N endVal : Nat,Cell A B 0 0→Cell A B N endVal→
  (∀ i x y : Nat,NLt i N→Cell A B i x→Cell A B (i+1) y→HitWitness x y)→endVal=N

def fiberCountPrefix (n i d : Nat) := Peanlib.Compare.tally (gcdTest n d) i
def fiberSumPrefix (n : Nat) (keys : List Nat) (i : Nat) := sumNat (keys.map (fiberCountPrefix n i))

theorem fiberReadGet (l : List Nat) (i : Fin l.length) : readNat l i.val=l.get i := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem fiberReadStrict {keys : List Nat} (hs : keys.Pairwise (·<·)) (i j : Nat) (hi:i<keys.length) (hj:j<keys.length)
    (h:i<j) : readNat keys i<readNat keys j :=
  Eq.mpr (congrArg₂ Nat.lt (fiberReadGet keys ⟨i,hi⟩) (fiberReadGet keys ⟨j,hj⟩))
    (pairwiseFiniteGet hs ⟨i,hi⟩ ⟨j,hj⟩ h)

theorem fiberReadInj {keys : List Nat} (hs : keys.Pairwise (·<·)) (i j : Nat) (hi:i<keys.length) (hj:j<keys.length)
    (h:readNat keys i=readNat keys j) : i=j := by
  apply Decidable.byContradiction
  intro ne
  by_cases lt:i<j
  · exact Nat.ne_of_lt (fiberReadStrict hs i j hi hj lt) h
  · exact Nat.ne_of_lt (fiberReadStrict hs j i hj hi (Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun e=>ne e.symm))) h.symm

theorem partMappedEnd (keys : List Nat) (f : Nat→Nat) :
    foldScan Nat.add (keys.map f) 0 keys.length=sumNat (keys.map f) :=
  (congrArg (foldScan Nat.add (keys.map f) 0) (mapLen f keys).symm).trans ((foldEndAdd _ 0).trans (Nat.zero_add _))

theorem partMappedStep (keys : List Nat) (f : Nat→Nat) {a b c d : Nat}
    (tf : Table a b (keys.length+1) (foldScan Nat.add (keys.map f) 0))
    (tg : Table c d keys.length (fun i=>f (readNat keys i))) :
    PartSumStep a b c d keys.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  have ey := cellUnique hy (tg i hi)
  have e : x+y=foldScan Nat.add (keys.map f) 0 (i+1) :=
    congrArg₂ Nat.add ex (ey.trans (readMap f keys i il).symm)
  exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))

theorem fiberPrefixHit (n i k : Nat) (h:Nat.gcd n i=k) :
    fiberCountPrefix n (i+1) k=(fiberCountPrefix n i k)+1 := by
  unfold fiberCountPrefix
  rw [Peanlib.Compare.tally]
  exact if_pos (show gcdTest n k i=true from decide_eq_true h)

theorem fiberPrefixMiss (n i k : Nat) (h:Nat.gcd n i≠k) :
    fiberCountPrefix n (i+1) k=fiberCountPrefix n i k := by
  unfold fiberCountPrefix
  rw [Peanlib.Compare.tally]
  exact if_neg (fun e=>h (of_decide_eq_true e))

theorem partitionHitValue (app : AppendLaw) (n i : Nat) (keys : List Nat)
    (hs : keys.Pairwise (·<·)) (hm:Nat.gcd n i∈keys) :
    HitWitness (fiberSumPrefix n keys i) (fiberSumPrefix n keys (i+1)) := by
  obtain ⟨j,hj,ej⟩ := sigmaIndexOfMem hm
  let L := keys.length
  let u := fiberCountPrefix n i
  let v := fiberCountPrefix n (i+1)
  let fu := foldScan Nat.add (keys.map u) 0
  let fv := foldScan Nat.add (keys.map v) 0
  intro reject
  apply tableExists app fu (L+1)
  intro a ra
  apply ra
  intro b tu
  apply tableExists app fv (L+1)
  intro c rc
  apply rc
  intro d tv
  apply tableExists app (fun i=>u (readNat keys i)) L
  intro e re
  apply re
  intro f ti
  apply tableExists app (fun i=>v (readNat keys i)) L
  intro g rg
  apply rg
  intro h tj
  have changes : PartItemChange e f g h L j := by
    intro r x y hr hx hy
    have ex := cellUnique hx (ti r hr)
    have ey := cellUnique hy (tj r hr)
    intro no
    apply no
    · intro er
      have eq : readNat keys r=Nat.gcd n i := er.symm ▸ ej
      have hit := fiberPrefixHit n i (readNat keys r) eq.symm
      exact ey.trans (hit.trans (congrArg (·+1) ex.symm))
    · intro ne
      have neq : Nat.gcd n i≠readNat keys r := fun eq=>
        ne (fiberReadInj hs r j ((nLtIff _ _).mp hr) hj (eq.symm.trans ej.symm))
      exact ey.trans ((fiberPrefixMiss n i (readNat keys r) neq).trans ex.symm)
  have endOld := Eq.mp (congrArg (Cell a b L) (partMappedEnd keys u)) (lastCell tu)
  have endNew := Eq.mp (congrArg (Cell c d L) (partMappedEnd keys v)) (lastCell tv)
  apply reject a
  intro next
  apply next b
  intro next
  apply next c
  intro next
  apply next d
  intro next
  apply next e
  intro next
  apply next f
  intro next
  apply next g
  intro next
  apply next h
  intro next
  apply next L
  intro next
  apply next j
  intro pack
  apply pack
  · exact firstCell tu
  · intro pack
    apply pack
    · exact firstCell tv
    · intro pack
      apply pack
      · exact endOld
      · intro pack
        apply pack
        · exact endNew
        · intro pack
          apply pack
          · exact (nLtIff _ _).mpr hj
          · intro pack
            apply pack
            · exact partMappedStep keys u tu ti
            · intro pack
              apply pack
              · exact partMappedStep keys v tv tj
              · exact changes

theorem fiberSumZero (n : Nat) (keys : List Nat) : fiberSumPrefix n keys 0=0 := by
  induction keys with
  | nil => rfl
  | cons a l ih => exact (congrArg (0+·) ih)

theorem partitionSumValue (app : AppendLaw) (law : PartitionTotalLaw) (n : Nat) (keys : List Nat)
    (hs : keys.Pairwise (·<·)) (allHits : ∀ i,i<n→Nat.gcd n i∈keys) :
    fiberSumPrefix n keys n=n := by
  apply Decidable.byContradiction
  intro bad
  let f := fiberSumPrefix n keys
  apply tableExists app f (n+1)
  intro a ra
  apply ra
  intro b tf
  have step : ∀ i x y,NLt i n→Cell a b i x→Cell a b (i+1) y→HitWitness x y := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := cellUnique hy (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
    exact Eq.mpr (congrArg₂ HitWitness ex ey) (partitionHitValue app n i keys hs (allHits i il))
  have start := Eq.mp (congrArg (Cell a b 0) (fiberSumZero n keys)) (firstCell tf)
  exact bad (law a b n _ start (lastCell tf) step)

theorem fiberCountEq (n d : Nat) : (gcdFiber n d).length=fiberCountPrefix n n d :=
  Peanlib.Compare.tallyLength (gcdTest n d) n []

theorem sumMapCongrMembers (keys : List Nat) (f g : Nat→Nat) (h:∀ d,d∈keys→f d=g d) :
    sumNat (keys.map f)=sumNat (keys.map g) := by
  induction keys with
  | nil => rfl
  | cons a l ih => exact congrArg₂ Nat.add (h a (List.Mem.head _)) (ih (fun d hd=>h d (List.Mem.tail a hd)))

def divisorTotientSum (n : Nat) : Nat := sumNat ((divisorNatList n).map CleanPhi)
def filteredTotientSum (n : Nat) : Nat := sumNat ((divNatFilter n (List.range (n+1))).map CleanPhi)

theorem divisorTotientComplement (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (quotLaw : QuotProductLaw) (n : Nat) :
    divisorTotientSum n=sumNat ((divisorNatList n).map (fun d=>CleanPhi (n/d))) := by
  let l := divisorNatList n
  let f := CleanPhi
  have eq := divisorComplementReverse strict bounds active order swapLaw quotLaw n
  exact (sigmaSumReverse (l.map f)).symm.trans ((congrArg sumNat (sigmaMapReverse f l).symm).trans
    ((congrArg (fun r=>sumNat (r.map f)) eq).trans (congrArg sumNat (sigmaMapComp (fun d=>n/d) f l))))

theorem divisorTotientSumValue (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (quotLaw : QuotProductLaw)
    (divBounds : DivScalarBoundsLaw) (app : AppendLaw) (forward : FiberForwardLaw) (reverse : FiberReverseLaw)
    (gcdDvd : GcdDivisorLaw) (mulStrict : FiberStrictLaw) (partition : PartitionTotalLaw) (n : Nat) :
    divisorTotientSum n=n := by
  by_cases nz:n=0
  · subst n; rfl
  · have hs : (divisorNatList n).Pairwise (·<·) := divNatFilterPairwise _ _ (divisorRangeStrict strict 1 n)
    have hm : ∀ i,i<n→Nat.gcd n i∈divisorNatList n := by
      intro i hi
      exact divScalarBackward divBounds n (Nat.gcd n i) (divisorDvdValue (gcdDvd n i _ (valueGcdGraph n i))) nz
    have e := divisorTotientComplement strict bounds active order swapLaw quotLaw n
    have bridge : ∀ d,d∈divisorNatList n→CleanPhi (n/d)=fiberCountPrefix n n d := fun d hd=>
      (totientFiberCount strict quotLaw forward reverse mulStrict n d (divNatPosBound hd).2.2).trans (fiberCountEq n d)
    exact e.trans ((sumMapCongrMembers (divisorNatList n) _ _ bridge).trans (partitionSumValue app partition n (divisorNatList n) hs hm))

theorem filteredTotientSumEq (n : Nat) : filteredTotientSum n=divisorTotientSum n := by
  unfold filteredTotientSum divisorTotientSum
  rw [cleanRangeRange' (n+1)]
  change sumNat ((divNatFilter n (0::List.range' 1 n)).map CleanPhi)=sumNat ((divNatFilter n (List.range' 1 n)).map CleanPhi)
  rw [divNatFilterStep]
  cases @decide (0∣n) (cleanDvdDec 0 n) with
  | false => rfl
  | true =>
    change 0+sumNat ((divNatFilter n (List.range' 1 n)).map CleanPhi)=_
    exact Nat.zero_add _

end Peanlib.ScopeListSum
