namespace Peanlib.ScopeListSum

abbrev AltEven (i : Nat) := NEx (fun k=>i=k+k)
abbrev AltStep (n a b c d L : Nat) :=
  ∀ i x y z : Nat,NLt i L→Cell a b i x→Cell c d i y→ChooseGraph n i z→
    NPair (AltEven i→NPair (Cell a b (i+1) (x+z)) (Cell c d (i+1) y))
      ((AltEven i→False)→NPair (Cell a b (i+1) x) (Cell c d (i+1) (y+z)))
abbrev AltRel (i x y z : Nat) := NPair (AltEven i→x=y+z) ((AltEven i→False)→y=x+z)
abbrev AltFlipLaw := ∀ i : Nat,NPair (AltEven (i+1)→(AltEven i→False)) ((AltEven i→False)→AltEven (i+1))
abbrev AltPrefixLaw := ∀ n L a b c d X Y Z : Nat,Cell a b 0 0→Cell c d 0 0→AltStep (n+1) a b c d (L+1)→
  Cell a b (L+1) X→Cell c d (L+1) Y→ChooseGraph n L Z→AltRel L X Y Z

def altPos (n i : Nat) : Nat := if i%2=0 then CleanChoose n i else 0
def altNeg (n i : Nat) : Nat := if i%2=0 then 0 else CleanChoose n i
def altTerm (n i : Nat) : Int := Int.pow (-1) i * Int.ofNat (CleanChoose n i)
def altFold (n : Nat) (l : List Nat) : Int := (l.map (altTerm n)).foldr Int.add 0
def altSum (n L : Nat) : Int := altFold n (List.range L)

theorem altEvenMod (i : Nat) : AltEven i ↔ i%2=0 :=
  (Peanlib.Compare.nEvenIff i).trans ((Peanlib.Compare.evenDvd i).trans (dvdModClean 2 i))

theorem altSignPow (i : Nat) : Int.pow (-1) i=(if i%2=0 then (1:Int) else -1) := by
  change (if i%2=0 then Int.ofNat (Nat.pow 1 i) else -Int.ofNat (Nat.pow 1 i))=_
  have hp : Nat.pow 1 i=1 := Nat.one_pow i
  rw [hp]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem altTermDiff (n i : Nat) : altTerm n i=Peanlib.ScopeSignedDifference.value (altPos n i) (altNeg n i) := by
  unfold altTerm altPos altNeg
  rw [altSignPow]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h,if_pos h]
    exact (Int.one_mul _).trans (Peanlib.ScopeSignedDifference.pos _).symm
  · rw [if_neg h,if_neg h,if_neg h]
    change -Int.ofNat (1*CleanChoose n i)=Peanlib.ScopeSignedDifference.value 0 (CleanChoose n i)
    rw [Nat.one_mul]
    exact (Peanlib.ScopeSignedDifference.negative _).symm

theorem altFoldDiff (n : Nat) (l : List Nat) :
    altFold n l=Peanlib.ScopeSignedDifference.value (sumNat (l.map (altPos n))) (sumNat (l.map (altNeg n))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change altTerm n a+altFold n l=Peanlib.ScopeSignedDifference.value
      (altPos n a+sumNat (l.map (altPos n))) (altNeg n a+sumNat (l.map (altNeg n)))
    exact (congrArg₂ Int.add (altTermDiff n a) ih).trans (Peanlib.ScopeSignedDifference.add _ _ _ _).symm

theorem altPrefixValue (app : AppendLaw) (total : FacTotal) (law : AltPrefixLaw) (n m : Nat) :
    altSum (n+1) (m+1)=altTerm n m := by
  apply Decidable.byContradiction
  intro bad
  let f := prefixSum (altPos (n+1))
  let g := prefixSum (altNeg (n+1))
  let L := m+1
  apply tableExists app f (L+1)
  intro a ha
  apply ha
  intro b tf
  apply tableExists app g (L+1)
  intro c hc
  apply hc
  intro d tg
  have step : AltStep (n+1) a b c d L := by
    intro i x y z hi hx hy hz
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := cellUnique hy (tg i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ez := (Peanlib.Compare.nChooseIff total (n+1) i z).mp hz
    have nf := tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il))
    have ng := tg (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il))
    intro reject
    apply reject
    · intro ev no
      have he := (altEvenMod i).mp ev
      have tp : altPos (n+1) i=CleanChoose (n+1) i := if_pos he
      have tn : altNeg (n+1) i=0 := if_pos he
      have ep : x+z=f (i+1) :=
        (congrArg₂ Nat.add ex (ez.trans tp.symm)).trans (prefixSumStep (altPos (n+1)) i).symm
      have en : y=g (i+1) := ey.trans ((Nat.add_zero _).symm.trans
        ((congrArg (g i+·) tn.symm).trans (prefixSumStep (altNeg (n+1)) i).symm))
      exact no (Eq.mpr (congrArg (Cell a b (i+1)) ep) nf) (Eq.mpr (congrArg (Cell c d (i+1)) en) ng)
    · intro odd no
      have ho : i%2≠0 := fun h=>odd ((altEvenMod i).mpr h)
      have tp : altPos (n+1) i=0 := if_neg ho
      have tn : altNeg (n+1) i=CleanChoose (n+1) i := if_neg ho
      have ep : x=f (i+1) := ex.trans ((Nat.add_zero _).symm.trans
        ((congrArg (f i+·) tp.symm).trans (prefixSumStep (altPos (n+1)) i).symm))
      have en : y+z=g (i+1) :=
        (congrArg₂ Nat.add ey (ez.trans tn.symm)).trans (prefixSumStep (altNeg (n+1)) i).symm
      exact no (Eq.mpr (congrArg (Cell a b (i+1)) ep) nf) (Eq.mpr (congrArg (Cell c d (i+1)) en) ng)
  have relation := law n m a b c d (f L) (g L) (CleanChoose n m)
    (firstCell tf) (firstCell tg) step (lastCell tf) (lastCell tg) ((Peanlib.Compare.nChooseIff total _ _ _).mpr rfl)
  apply relation
  intro evenCase oddCase
  by_cases h:m%2=0
  · have ev := evenCase ((altEvenMod m).mpr h)
    have diff := (Peanlib.ScopeSignedDifference.eq (f L) (g L) (CleanChoose n m) 0).mpr ((Nat.add_zero _).trans ev)
    have term := altTermDiff n m
    have term' : altTerm n m=Peanlib.ScopeSignedDifference.value (CleanChoose n m) 0 := by
      unfold altPos altNeg at term
      rw [if_pos h,if_pos h] at term
      exact term
    exact bad ((altFoldDiff (n+1) (List.range L)).trans (diff.trans term'.symm))
  · have odd := oddCase (fun e=>h ((altEvenMod m).mp e))
    have diff := (Peanlib.ScopeSignedDifference.eq (f L) (g L) 0 (CleanChoose n m)).mpr (odd.symm.trans (Nat.add_zero _).symm)
    have term := altTermDiff n m
    have term' : altTerm n m=Peanlib.ScopeSignedDifference.value 0 (CleanChoose n m) := by
      unfold altPos altNeg at term
      rw [if_neg h,if_neg h] at term
      exact term
    exact bad ((altFoldDiff (n+1) (List.range L)).trans (diff.trans term'.symm))

theorem cleanIntMulZero (z : Int) : z*0=0 := by cases z <;> rfl

theorem altFullValue (app : AppendLaw) (total : FacTotal) (law : AltPrefixLaw) (n : Nat) :
    altSum n (n+1)=(if n=0 then (1:Int) else 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := altPrefixValue app total law n (n+1)
    refine h.trans ?_
    rw [if_neg (fun e=>Nat.noConfusion e)]
    change Int.pow (-1) (n+1) * Int.ofNat (Peanlib.Compare.chooseNat n (n+1))=0
    rw [Peanlib.Compare.chooseEmpty (Nat.lt_succ_self n)]
    exact cleanIntMulZero _

end Peanlib.ScopeListSum
