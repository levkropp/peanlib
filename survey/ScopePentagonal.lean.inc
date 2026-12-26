namespace Peanlib.ScopeListSum
abbrev pentPN (t:Nat) := (t+1)*(3*t+2)
abbrev pentMN (t:Nat) := (t+1)*(3*t+4)
def cleanPentagonal (k:Int) : Nat := Int.toNat (Int.ediv (Int.mul k (Int.sub (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))) (Int.ofNat 2))
def cleanPentNumerator (k:Int) : Int := Int.mul k (Int.sub (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))
def cleanPentPlusNumerator (k:Int) : Int := Int.mul k (Int.add (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))
theorem pentNumPos (t:Nat) : cleanPentNumerator (Int.ofNat (t+1))=Int.ofNat (pentPN t) := by
  change Int.mul (Int.ofNat (t+1)) (Int.subNatNat (3*t+3) 1)=_
  have h:1≤3*t+3 := Nat.le_add_left 1 (3*t+2)
  unfold Int.subNatNat
  rw [subZero h]
  rfl
theorem pentNumNeg (t:Nat) : cleanPentNumerator (Int.negSucc t)=Int.ofNat (pentMN t) := rfl
theorem pentPlusPos (t:Nat) : cleanPentPlusNumerator (Int.ofNat (t+1))=Int.ofNat (pentMN t) := rfl
theorem pentPlusNeg (t:Nat) : cleanPentPlusNumerator (Int.negSucc t)=Int.ofNat (pentPN t) := rfl
theorem pentPos (t:Nat) : cleanPentagonal (Int.ofNat (t+1))=pentPN t/2 := by
  change Int.toNat (Int.ediv (cleanPentNumerator (Int.ofNat (t+1))) 2)=_
  rw [pentNumPos]; rfl
theorem pentNeg (t:Nat) : cleanPentagonal (Int.negSucc t)=pentMN t/2 := rfl

abbrev PentDiv (num q r:Nat) := NPair (NLt r 2) (2*q+r=num)
abbrev PentPosDivision := ∀ t q r,PentDiv (pentPN t) q r→2*q=pentPN t
abbrev PentNegDivision := ∀ t q r,PentDiv (pentMN t) q r→2*q=pentMN t
abbrev PentPosStrict := ∀ t u x y,NLt t u→2*x=pentPN t→2*y=pentPN u→NLt x y
abbrev PentNegStrict := ∀ t u x y,NLt t u→2*x=pentMN t→2*y=pentMN u→NLt x y
abbrev PentPosPositive := ∀ t x,2*x=pentPN t→NLt 0 x
abbrev PentNegPositive := ∀ t x,2*x=pentMN t→NLt 0 x
abbrev PentPosNeg := ∀ t x y,2*x=pentPN t→2*y=pentMN t→NLt x y
abbrev PentNegNext := ∀ t x y,2*x=pentMN t→2*y=pentPN (t+1)→NLt x y
abbrev PentDisjoint := ∀ t u x y,2*x=pentPN t→2*y=pentMN u→x≠y

theorem pentDivWitness (n:Nat) : PentDiv n (n/2) (n%2) := fun no=>no ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _))) (splitNat (Nat.zero_lt_succ _) n)

theorem pentPosGraph (law:PentPosDivision) (t:Nat) : 2*cleanPentagonal (Int.ofNat (t+1))=pentPN t := by
  rw [pentPos]
  exact law t _ _ (pentDivWitness (pentPN t))

theorem pentNegGraph (law:PentNegDivision) (t:Nat) : 2*cleanPentagonal (Int.negSucc t)=pentMN t := by
  rw [pentNeg]
  exact law t _ _ (pentDivWitness (pentMN t))

theorem pentDoubleCancel (x y:Nat) (h:2*x=2*y) : x=y := by
  induction x generalizing y with
  | zero=>cases y with | zero=>rfl | succ y=>cases h
  | succ x ih=>cases y with | zero=>cases h | succ y=>exact congrArg Nat.succ (ih y (Nat.succ.inj (Nat.succ.inj h)))

theorem pentNatCastValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.ofNat (cleanPentagonal k)=Int.ediv (cleanPentNumerator k) 2 := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>
      have e:=pentPosGraph pl t
      rw [pentPos,pentNumPos]
      exact congrArg Int.ofNat (pentDoubleCancel _ _ ((congrArg (2*·) (pentPos t)).symm.trans (e.trans (pl t _ _ (pentDivWitness (pentPN t))).symm)))
  | negSucc t=>
    have e:=pentNegGraph ml t
    rw [pentNeg,pentNumNeg]
    exact congrArg Int.ofNat (pentDoubleCancel _ _ ((congrArg (2*·) (pentNeg t)).symm.trans (e.trans (ml t _ _ (pentDivWitness (pentMN t))).symm)))

theorem pentNegNumerator (k:Int) : cleanPentNumerator (-k)=cleanPentPlusNumerator k := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>exact (pentNumNeg t).trans (pentPlusPos t).symm
  | negSucc t=>exact (pentNumPos t).trans (pentPlusNeg t).symm

theorem pentDefValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : cleanPentagonal k=Int.toNat (Int.ediv (cleanPentNumerator k) 2) := by
  have e:=congrArg Int.toNat (pentNatCastValue pl ml k)
  exact e

theorem pentNegValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : cleanPentagonal (-k)=Int.toNat (Int.ediv (cleanPentPlusNumerator k) 2) :=
  (pentDefValue pl ml (-k)).trans (congrArg (fun z=>Int.toNat (Int.ediv z 2)) (pentNegNumerator k))

theorem pentDoubleValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.mul (Int.ofNat 2) (Int.ofNat (cleanPentagonal k))=cleanPentNumerator k := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>rw [pentNumPos]; exact congrArg Int.ofNat (pentPosGraph pl t)
  | negSucc t=>rw [pentNumNeg]; exact congrArg Int.ofNat (pentNegGraph ml t)

theorem pentDoubleNegValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.mul (Int.ofNat 2) (Int.ofNat (cleanPentagonal (-k)))=cleanPentPlusNumerator k :=
  (pentDoubleValue pl ml (-k)).trans (pentNegNumerator k)
end Peanlib.ScopeListSum
