import FibDetInterpret
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CatalanTransport
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntFibRecPort Peanlib.IntCassini Peanlib.FibDetInterpret Peanlib.ENatPowCompare Peanlib.SignedEncoding Peanlib.ZModInt Peanlib.IntUnit

theorem negMulNeg (a b:Int) : (-a)*(-b)=a*b := by
  rw [intNegMulXCF,intMulCommXCF a (-b),intNegMulXCF,intNegNegCF,intMulCommXCF b a]
theorem evenDoubleStep (n:Nat) : Even (Int.ofNat n.succ.succ) ↔ Even (Int.ofNat n) := by
  constructor
  · intro h
    have hh:¬Even (Int.ofNat n.succ) := (evenNextCF (Int.ofNat n.succ)).mp h
    cases cleanDecEven (Int.ofNat n) with
    | isTrue he => exact he
    | isFalse he => exact False.elim (hh ((evenNextCF (Int.ofNat n)).mpr he))
  · intro h
    have hh:¬Even (Int.ofNat n.succ) := fun h1=>((evenNextCF (Int.ofNat n)).mp h1) h
    exact (evenNextCF (Int.ofNat n.succ)).mpr hh

theorem evenDoubleAdd (n m:Nat) : Even (Int.ofNat (n+m+m)) ↔ Even (Int.ofNat n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e:n+m.succ+m.succ=(n+m+m).succ.succ := by rw [Nat.add_succ,Nat.add_succ,Nat.succ_add]
    rw [e]
    exact (evenDoubleStep _).trans ih

theorem detSq (p n:Nat) : detVal p n*detVal p n=iFib (Int.ofNat p-Int.ofNat n)*iFib (Int.ofNat p-Int.ofNat n) := by
  cases cleanDecEven (Int.ofNat n) with
  | isTrue e => rw [detEven p n e]
  | isFalse e => rw [detOdd p n e,negMulNeg]
theorem detProduct (p n r s:Nat) : detVal p n*detVal (p+r+r) (n+s+s)=iFib (Int.ofNat p-Int.ofNat n)*iFib (Int.ofNat (p+r+r)-Int.ofNat (n+s+s)) := by
  cases cleanDecEven (Int.ofNat n) with
  | isTrue e => rw [detEven p n e,detEven (p+r+r) (n+s+s) ((evenDoubleAdd n s).mpr e)]
  | isFalse e => rw [detOdd p n e,detOdd (p+r+r) (n+s+s) (fun h=>e ((evenDoubleAdd n s).mp h)),negMulNeg]

theorem evenZero : Even (Int.ofNat 0) := ⟨0,rfl⟩
theorem absEven (x:Int) : Even (Int.ofNat x.natAbs) ↔ (Even (Int.ofNat (encode x).pos) ∧ Even (Int.ofNat (encode x).neg)) := by
  cases x with
  | ofNat n => exact ⟨fun h=>⟨h,evenZero⟩,And.left⟩
  | negSucc n => exact ⟨fun h=>⟨evenZero,h⟩,And.right⟩
theorem noBothOdd (x:Int) (hp:¬Even (Int.ofNat (encode x).pos)) (hn:¬Even (Int.ofNat (encode x).neg)) : False := by
  cases x with
  | ofNat n => exact hn evenZero
  | negSucc n => exact hp evenZero

theorem decodeAsSub (a b:Nat) : decode ⟨a,b⟩=Int.ofNat a-Int.ofNat b:= Peanis.Analysis.Difference.as_sub a b

theorem encodeDiff (x:Int) : Int.ofNat (encode x).pos-Int.ofNat (encode x).neg=x := (decodeAsSub _ _).symm.trans (decode_encode x)
theorem encodeSum (x a:Int) : Int.ofNat ((encode x).pos+(encode a).pos)-Int.ofNat ((encode x).neg+(encode a).neg)=x+a :=
  (decodeAsSub _ _).symm.trans ((rawAdd_correct (encode x) (encode a)).trans (congrArg₂ Int.add (decode_encode x) (decode_encode a)))
theorem encodeDoubleSum (x a:Int) : Int.ofNat ((encode x).pos+(encode a).pos+(encode a).pos)-Int.ofNat ((encode x).neg+(encode a).neg+(encode a).neg)=x+2*a := by
  have e:(decode (rawAdd (rawAdd (encode x) (encode a)) (encode a)))=(x+a)+a :=
    (rawAdd_correct _ _).trans (congrArg₂ Int.add ((rawAdd_correct _ _).trans (congrArg₂ Int.add (decode_encode x) (decode_encode a))) (decode_encode a))
  exact (decodeAsSub _ _).symm.trans (e.trans ((intAddAssocClean _ _ _).trans (congrArg (x+·) (intTwoMulClean a).symm)))
end Peanlib.CatalanTransport
#print axioms Peanlib.CatalanTransport.detSq
#print axioms Peanlib.CatalanTransport.detProduct
#print axioms Peanlib.CatalanTransport.absEven
#print axioms Peanlib.CatalanTransport.noBothOdd
#print axioms Peanlib.CatalanTransport.encodeDiff
#print axioms Peanlib.CatalanTransport.encodeSum
#print axioms Peanlib.CatalanTransport.encodeDoubleSum
