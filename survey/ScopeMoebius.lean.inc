namespace Peanlib.ScopeListSum

theorem sqCorrectFromLaws (laws : SqLaws) (n : Nat) : cleanMinSqFac n=none ↔ cleanSquarefree n :=
  (sqSearchCorrect laws n).trans (sqPSFIff laws n)

theorem cleanSqCorrectActual (n : Nat) : cleanMinSqFac n=none ↔ cleanSquarefree n := by
  constructor
  · intro h x hx
    apply (factorUnitOne x).mpr
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro candidate rest
    apply rest
    intro start rest
    apply rest
    intro transfer rest
    apply rest
    intro promote rest
    apply rest
    intro strip rest
    apply rest
    intro stop rest
    apply rest
    intro nonunit rest
    apply rest
    intro quot rest
    apply rest
    intro two primeDvd
    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
    exact bad ((factorUnitOne x).mp (((sqCorrectFromLaws laws n).mp h) x hx))
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro candidate rest
    apply rest
    intro start rest
    apply rest
    intro transfer rest
    apply rest
    intro promote rest
    apply rest
    intro strip rest
    apply rest
    intro stop rest
    apply rest
    intro nonunit rest
    apply rest
    intro quot rest
    apply rest
    intro two primeDvd
    exact bad ((sqCorrectFromLaws ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩ n).mpr h)

def cleanSquarefreeDec (n : Nat) : Decidable (cleanSquarefree n) :=
  decidable_of_iff' (cleanMinSqFac n=none) (cleanSqCorrectActual n).symm

def cleanMoebius (n : Nat) : Int :=
  @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) (Int.pow (-1) (primeCard n)) 0

def cleanIntAbs (x : Int) : Int := @Max.max Int Int.instMax x (-x)

theorem moebiusSignPow (i : Nat) : Int.pow (-1) i=(if i%2=0 then (1:Int) else -1) := by
  change (if i%2=0 then Int.ofNat (Nat.pow 1 i) else -Int.ofNat (Nat.pow 1 i))=_
  have hp : Nat.pow 1 i=1 := Nat.one_pow i
  rw [hp]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem moebiusSignEqOr (i : Nat) : Int.pow (-1) i=1 ∨ Int.pow (-1) i=-1 := by
  by_cases h:i%2=0
  · exact Or.inl ((moebiusSignPow i).trans (if_pos h))
  · exact Or.inr ((moebiusSignPow i).trans (if_neg h))

theorem moebiusEval (laws : SqLaws) (n : Nat) :
    cleanMoebius n=(if cleanMinSqFac n=none then Int.pow (-1) (primeCard n) else 0) := by
  unfold cleanMoebius
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanMinSqFac n=none
  · rw [if_pos ((sqCorrectFromLaws laws n).mp h),if_pos h]
  · rw [if_neg (fun sf=>h ((sqCorrectFromLaws laws n).mpr sf)),if_neg h]

theorem moebiusOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    cleanMoebius n=Int.pow (-1) (primeCard n) :=
  (moebiusEval laws n).trans (if_pos ((sqCorrectFromLaws laws n).mpr h))

theorem moebiusZeroOfNot (laws : SqLaws) (n : Nat) (h:¬cleanSquarefree n) : cleanMoebius n=0 :=
  (moebiusEval laws n).trans (if_neg (fun e=>h ((sqCorrectFromLaws laws n).mp e)))

theorem moebiusApplyOne (laws : SqLaws) : cleanMoebius 1=1 := by
  exact (moebiusEval laws 1).trans (if_pos (by rfl))

theorem moebiusNeZeroSquarefree (laws : SqLaws) (n : Nat) : cleanMoebius n≠0 ↔ cleanSquarefree n := by
  constructor
  · intro nz
    let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
    apply Decidable.byContradiction
    intro h
    exact nz (moebiusZeroOfNot laws n h)
  · intro sf h
    have e := moebiusOfSquarefree laws n sf
    cases moebiusSignEqOr (primeCard n) with
    | inl hu =>
      have no : (1:Int)=0 := hu.symm.trans (e.symm.trans h)
      cases no
    | inr hu =>
      have no : (-1:Int)=0 := hu.symm.trans (e.symm.trans h)
      cases no

theorem moebiusEqOr (laws : SqLaws) (n : Nat) : cleanMoebius n=0 ∨ cleanMoebius n=1 ∨ cleanMoebius n=-1 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · apply Or.inr
    have e := moebiusOfSquarefree laws n h
    cases moebiusSignEqOr (primeCard n) with
    | inl he => exact Or.inl (e.trans he)
    | inr he => exact Or.inr (e.trans he)
  · exact Or.inl (moebiusZeroOfNot laws n h)

theorem moebiusNeZeroEqOr (laws : SqLaws) (n : Nat) : cleanMoebius n≠0 ↔ cleanMoebius n=1 ∨ cleanMoebius n=-1 := by
  constructor
  · intro h
    cases moebiusEqOr laws n with
    | inl e => exact False.elim (h e)
    | inr e => exact e
  · intro h z
    cases h with
    | inl e => have no : (1:Int)=0 := e.symm.trans z; cases no
    | inr e => have no : (-1:Int)=0 := e.symm.trans z; cases no

theorem moebiusSqOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    Int.pow (cleanMoebius n) 2=1 := by
  cases (moebiusNeZeroEqOr laws n).mp ((moebiusNeZeroSquarefree laws n).mpr h) with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem absMoebiusOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    cleanIntAbs (cleanMoebius n)=1 := by
  cases (moebiusNeZeroEqOr laws n).mp ((moebiusNeZeroSquarefree laws n).mpr h) with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem moebiusSq (laws : SqLaws) (n : Nat) : Int.pow (cleanMoebius n) 2=
    @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) 1 0 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · rw [if_pos h]
    exact moebiusSqOfSquarefree laws n h
  · rw [if_neg h,moebiusZeroOfNot laws n h]; rfl

theorem absMoebius (laws : SqLaws) (n : Nat) : cleanIntAbs (cleanMoebius n)=
    @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) 1 0 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · rw [if_pos h]
    exact absMoebiusOfSquarefree laws n h
  · rw [if_neg h,moebiusZeroOfNot laws n h]; rfl

theorem absMoebiusLeOne (laws : SqLaws) (n : Nat) : cleanIntAbs (cleanMoebius n)≤1 := by
  rw [absMoebius laws n]
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · exact Eq.mpr (congrArg (fun t : Int=>t≤1) (if_pos h)) (show (1:Int)≤1 from Int.NonNeg.mk 0)
  · exact Eq.mpr (congrArg (fun t : Int=>t≤1) (if_neg h)) (show (0:Int)≤1 from Int.NonNeg.mk 1)

end Peanlib.ScopeListSum
