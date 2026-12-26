import IntPrimeSupport
import IntFibRecSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedCongr Peanlib.SignedDiv Peanlib.IntXgcd Peanlib.ZModInt Peanlib.Compare Peanlib.IntUnit Peanlib.SignedMagnitude
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev dvdR (a b : Nat) : Prop := ∃ q : Nat, a*q=b
abbrev coprimeR (a b : Nat) : Prop := ∀ d : Nat, dvdR d a → dvdR d b → d=1

theorem gcdOne (a : Nat) : Nat.Coprime a 1 :=
  dvdEqual (gcdGreatest a 1).2.1 ⟨Nat.gcd a 1,(Nat.one_mul _).symm⟩

theorem reducedRealize (a b : Nat) (h : Nat.Coprime a b) : coprimeR a b := by
  intro d da db
  have e := (gcdGreatest a b).2.2 d ((dvdIff _ _).mp da) ((dvdIff _ _).mp db)
  have hg : Nat.gcd a b = 1 := h
  rw [hg] at e
  exact dvdEqual e ⟨d,(Nat.one_mul _).symm⟩

def rint (z : Int) : Rat := ⟨z,1,fun e => Nat.noConfusion e,gcdOne z.natAbs⟩
theorem ratFields {a b : Rat} (hn : a.num=b.num) (hd : a.den=b.den) : a=b := by
  cases a using Rat.rec with
  | mk' n d h c =>
    cases b using Rat.rec with
    | mk' m e h' c' =>
      change n=m at hn; change d=e at hd
      cases hn; cases hd
      rfl

theorem absNeg (a : Int) : (Int.neg a).natAbs = a.natAbs := by
  cases a with
  | ofNat a => exact Int.natAbs_negOfNat a
  | negSucc a => rfl

theorem natAbsZero {z : Int} (h : z.natAbs=0) : z=0 := (natAbsZeroCF z).mp h

theorem coprimeSwap {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime b a :=
  let hg := gcdGreatest b a
  reducedRealize a b h _ ((dvdIff _ _).mpr hg.2.1) ((dvdIff _ _).mpr hg.1)

theorem intZeroNotLt : ¬ (0 : Int) < 0 := by decide

theorem negNumNeZero {a : Int} (h : a < 0) : a ≠ 0 :=
  fun e => intZeroNotLt (e ▸ h)

theorem posNumNeZero {a : Int} (h : 0 < a) : a ≠ 0 :=
  fun e => intZeroNotLt (e ▸ h)

def rinv (a : Rat) : Rat :=
  if h : a.num < 0 then
    ⟨Int.neg (Int.ofNat a.den),a.num.natAbs,fun e => negNumNeZero h (natAbsZero e),
      Eq.mpr (congrArg (fun v => Nat.Coprime v a.num.natAbs) (absNeg (Int.ofNat a.den))) (coprimeSwap a.reduced)⟩
  else if h : 0 < a.num then
    ⟨Int.ofNat a.den,a.num.natAbs,fun e => posNumNeZero h (natAbsZero e),coprimeSwap a.reduced⟩
  else a


theorem powOne (n : Nat) : Nat.pow 1 n=1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>change Nat.pow 1 n*1=1; rw [ih]
def negOnePowRat (n : Nat) : Rat :=
  ⟨Int.pow (-1) n,Nat.pow 1 n,fun e=>Nat.noConfusion ((powOne n).symm.trans e),
    Eq.mpr (congrArg (Nat.Coprime (Int.pow (-1) n).natAbs) (powOne n)) (gcdOne _)⟩
def negOneZPowRat (z : Int) : Rat :=
  match z with
  | .ofNat n=>negOnePowRat n
  | .negSucc n=>rinv (negOnePowRat (n+1))
theorem negOnePowEven (n : Nat) (h : Even (Int.ofNat n)) : negOnePowRat n=rint 1 := by
  have hp : n%2=0 := Int.ofNat.inj ((evenIffCF _).mp h)
  apply ratFields
  · change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))=1
    rw [if_pos hp,powOne]
    rfl
  · exact powOne n
theorem negOnePowOdd (n : Nat) (h : ¬ Even (Int.ofNat n)) : negOnePowRat n=rint (-1) := by
  have hp : n%2≠0 := fun e=>h ((evenIffCF _).mpr (congrArg Int.ofNat e))
  apply ratFields
  · change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))=(-1)
    rw [if_neg hp,powOne]
    rfl
  · exact powOne n
theorem negOneZPowEven (z:Int) (h:Even z) : negOneZPowRat z=rint 1 := by
  cases z with
  | ofNat n=>exact negOnePowEven n h
  | negSucc n=>
    have hp : Even (Int.ofNat (n+1)) := (evenNegCF (Int.ofNat (n+1))).mp h
    change rinv (negOnePowRat (n+1))=rint 1
    rw [negOnePowEven _ hp]
    rfl
theorem negOneZPowOdd (z:Int) (h:¬Even z) : negOneZPowRat z=rint (-1) := by
  cases z with
  | ofNat n=>exact negOnePowOdd n h
  | negSucc n=>
    have hp : ¬ Even (Int.ofNat (n+1)) := fun e=>h ((evenNegCF (Int.ofNat (n+1))).mpr e)
    change rinv (negOnePowRat (n+1))=rint (-1)
    rw [negOnePowOdd _ hp]
    rfl
theorem negOneZPowDen (z:Int) : (negOneZPowRat z).den=1 := by
  cases cleanDecEven z with
  | isTrue h=>exact congrArg Rat.den (negOneZPowEven z h)
  | isFalse h=>exact congrArg Rat.den (negOneZPowOdd z h)
theorem mulIntDenOne (q : Rat) (y : Int) (hq : q.den=1) : (q.den/Nat.gcd y.natAbs q.den)*(1/Nat.gcd q.num.natAbs 1)=1 := by
  rw [hq,gcdOne y.natAbs,gcdOne q.num.natAbs]
def mulIntRat (q : Rat) (y : Int) (hq : q.den=1) : Rat :=
  let g := Nat.gcd q.num.natAbs 1
  let h := Nat.gcd y.natAbs q.den
  let num := (q.num/Int.ofNat g)*(y/Int.ofNat h)
  let den := (q.den/h)*(1/g)
  ⟨num,den,fun e=>Nat.noConfusion ((mulIntDenOne q y hq).symm.trans e),
    Eq.mpr (congrArg (Nat.Coprime num.natAbs) (mulIntDenOne q y hq)) (gcdOne _)⟩
theorem natDivOne (n:Nat) : n/1=n := (Nat.one_mul _).symm.trans (mulQuot ⟨n,(Nat.one_mul _).symm⟩)
theorem intDivOne (z:Int) : z/Int.ofNat 1=z := by
  cases z with
  | ofNat n=>exact congrArg Int.ofNat (natDivOne n)
  | negSucc n=>exact congrArg Int.negSucc (natDivOne n)
theorem mulIntRatValue (q : Rat) (y : Int) (hq : q.den=1) : mulIntRat q y hq=rint (q.num*y) := by
  apply ratFields
  · change (q.num/Int.ofNat (Nat.gcd q.num.natAbs 1))*(y/Int.ofNat (Nat.gcd y.natAbs q.den))=q.num*y
    rw [hq,gcdOne q.num.natAbs,gcdOne y.natAbs,intDivOne,intDivOne]
  · exact mulIntDenOne q y hq
end Peanlib.IntFibRecPort
#print axioms Peanlib.IntFibRecPort.negOneZPowRat
#print axioms Peanlib.IntFibRecPort.negOneZPowEven
#print axioms Peanlib.IntFibRecPort.negOneZPowOdd
#print axioms Peanlib.IntFibRecPort.mulIntRat
#print axioms Peanlib.IntFibRecPort.mulIntRatValue
