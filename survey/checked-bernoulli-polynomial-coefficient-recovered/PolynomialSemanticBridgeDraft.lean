/- Native source bridge only. PA closure and fresh source gates separate. -/
import Mathlib.NumberTheory.BernoulliPolynomials
import FaulhaberNativeExactSupport
namespace Peanlib.BernPolyRecovered
open Peanlib.BernoulliMirror Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeExactSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge
open Peanlib.RatPowerSupport Peanlib.BernGraph
open Finset
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

def coeffTerm (n i k:Nat):Rat :=
  if n-k=i then rmul pc (cleanSignedBern k) (rnat (Nat.choose n k)) else rzero
def coeffFold (n i:Nat):Rat := cleanRange n.succ (coeffTerm n i)
def evalTerm (n k:Nat)(x:Rat):Rat :=
  rmul pc (rmul pc (cleanSignedBern k) (rnat (Nat.choose n k))) (rpow pcPow x (n-k))
def evalFold (n:Nat)(x:Rat):Rat := cleanRange n.succ (fun k=>evalTerm n k x)
def coeffRhs (n i:Nat):Rat :=
  if i≤n then rmul pc (cleanSignedBern (n-i)) (rnat (Nat.choose n i)) else rzero

def rawCoeffTarget : Prop := ∀ n i:Nat,
  (Polynomial.bernoulli n).coeff i =
  if i≤n then (_root_.bernoulli (n-i) * Nat.choose n i) else 0
def codedCoeffTarget : Prop := ∀ n i:Nat,coeffFold n i=coeffRhs n i
def rawZeroTarget : Prop := ∀ n:Nat,(Polynomial.bernoulli n).eval 0=_root_.bernoulli n
def codedZeroTarget : Prop := ∀ n:Nat,evalFold n rzero=cleanSignedBern n
def rawOneTarget : Prop := ∀ n:Nat,(Polynomial.bernoulli n).eval 1=bernoulli' n
def codedOneTarget : Prop := ∀ n:Nat,evalFold n rone=cleanBern n
def rawSubTarget : Prop := ∀ n p:Nat,
  ((p+1:Rat) * ∑ k ∈ range n,(k:Rat)^p) =
    (Polynomial.bernoulli p.succ).eval (n:Rat)-_root_.bernoulli p.succ
def codedSubTarget : Prop := ∀ n p:Nat,
  rmul pc (radd ac (rnat p) rone) (cleanFaulhaberL n p)=
    rsub ac (evalFold p.succ (rnat n)) (cleanSignedBern p.succ)
def rawSuccTarget : Prop := ∀ n p:Nat,
  (Polynomial.bernoulli p.succ).eval (n:Rat)=_root_.bernoulli p.succ+
    (p+1)*∑ k ∈ range n,(k:Rat)^p
def codedSuccTarget : Prop := ∀ n p:Nat,
  evalFold p.succ (rnat n)=radd ac (cleanSignedBern p.succ)
    (rmul pc (radd ac (rnat p) rone) (cleanFaulhaberL n p))

theorem rangeNative (n:Nat)(f:Nat→Rat) : cleanRange n f = ∑ k ∈ range n,f k := by
  with_unfolding_all rfl
theorem bernNative (n:Nat) : cleanBern n = bernoulli' n := by
  with_unfolding_all rfl
theorem signedNative (n:Nat) : cleanSignedBern n = _root_.bernoulli n := by
  with_unfolding_all rfl
theorem mulNative (x y:Rat) : rmul pc x y = x*y := by
  with_unfolding_all rfl
theorem addNative (x y:Rat) : radd ac x y = x+y := by
  with_unfolding_all rfl
theorem subNative (x y:Rat) : rsub ac x y = x-y := by
  with_unfolding_all rfl
theorem natNative (n:Nat) : rnat n = (n:Rat) := by
  with_unfolding_all rfl
theorem zeroNative : rzero = (0:Rat) := by with_unfolding_all rfl
theorem oneNative : rone = (1:Rat) := by with_unfolding_all rfl
theorem powNative (x:Rat)(n:Nat) : rpow pcPow x n = x^n := by with_unfolding_all rfl
theorem lhsNative (n p:Nat) : cleanFaulhaberL n p = ∑ k ∈ range n,(k:Rat)^p := by
  unfold cleanFaulhaberL
  rw [rangeNative]
  apply Finset.sum_congr rfl
  intro k _
  rw [powNative,natNative]
theorem coeffRhsNative (n i:Nat) : coeffRhs n i = if i≤n then (_root_.bernoulli (n-i)*Nat.choose n i) else 0 := by
  unfold coeffRhs
  simp only [mulNative,signedNative,natNative,zeroNative]
theorem coeffProjection (n i:Nat):(Polynomial.bernoulli n).coeff i=coeffFold n i := by
  unfold Polynomial.bernoulli coeffFold
  rw [Polynomial.finsetSum_coeff,rangeNative]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_monomial]
  unfold coeffTerm
  simp only [mulNative,signedNative,natNative,zeroNative]
theorem evalProjection (n:Nat)(x:Rat):(Polynomial.bernoulli n).eval x=evalFold n x := by
  unfold Polynomial.bernoulli evalFold
  rw [Polynomial.eval_finsetSum,rangeNative]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_monomial]
  unfold evalTerm
  simp only [mulNative,signedNative,natNative,powNative]

theorem coeffEquiv : rawCoeffTarget↔codedCoeffTarget := by
  unfold rawCoeffTarget codedCoeffTarget
  simp only [coeffProjection,←coeffRhsNative]
theorem zeroEquiv : rawZeroTarget↔codedZeroTarget := by
  unfold rawZeroTarget codedZeroTarget
  simp only [evalProjection,zeroNative,signedNative]
theorem oneEquiv : rawOneTarget↔codedOneTarget := by
  unfold rawOneTarget codedOneTarget
  simp only [evalProjection,oneNative,bernNative]
theorem subEquiv : rawSubTarget↔codedSubTarget := by
  unfold rawSubTarget codedSubTarget
  simp only [evalProjection,mulNative,addNative,natNative,oneNative,lhsNative,subNative,signedNative]
theorem succEquiv : rawSuccTarget↔codedSuccTarget := by
  unfold rawSuccTarget codedSuccTarget
  simp only [evalProjection,mulNative,addNative,natNative,oneNative,lhsNative,signedNative]
end Peanlib.BernPolyRecovered
#print axioms Peanlib.BernPolyRecovered.coeffEquiv
#print axioms Peanlib.BernPolyRecovered.zeroEquiv
#print axioms Peanlib.BernPolyRecovered.oneEquiv
#print axioms Peanlib.BernPolyRecovered.subEquiv
#print axioms Peanlib.BernPolyRecovered.succEquiv
