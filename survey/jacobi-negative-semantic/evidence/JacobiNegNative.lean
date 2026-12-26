import JacobiNegFormal
import JacobiSuppNative
namespace Peanlib.JacobiNegNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative Peanlib.JacobiSuppNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev PrimeNegLaw := ∀ p a A x y w:Nat, PrimePA p→p≠2→SignedRow p a A x→SignedRow p A a y→CharGraph p 1 5 w→CongPA 3 y (w*x)
abbrev JacobiNegLaw := ∀ a A c d n v x y w:Nat, GoodGraph c d n→FGraph c d n v→JGraphSigned a A c d n x→
  JGraphSigned A a c d n y→CharGraph v 1 5 w→CongPA 3 y (w*x)
theorem checked : NPair AppendLaw (NPair PrimeNegLaw JacobiNegLaw) := Peanlib.JacobiNegLinks.exportedNegative

theorem negPos (a:Int) : LegendreSignedNative.posPart (Int.neg a)=LegendreSignedNative.negPart a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl
theorem negNeg (a:Int) : LegendreSignedNative.negPart (Int.neg a)=LegendreSignedNative.posPart a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem primeNeg (p:Nat) [hp:Fact (factorPrime p)] (h2:p≠2) (a:Int) :
  cleanLegendre p hp.out (Int.neg a)=Int.mul (decode3 (chiCode p 1 5)) (cleanLegendre p hp.out a) := by
  apply Decidable.byContradiction
  intro bad
  have hrow:=signedRow p hp.out (Int.neg a)
  rw [negPos,negNeg] at hrow
  apply checked
  intro _ rest
  apply rest
  intro law _
  have h := law p (LegendreSignedNative.posPart a) (LegendreSignedNative.negPart a) (code p a) (code p (Int.neg a)) (chiCode p 1 5)
    (primePAFromValue p hp.out) h2 (signedRow p hp.out a) hrow (chiGraph p 1 5)
  apply bad
  exact (codeDecode p hp.out (Int.neg a)).symm.trans ((residueDecode h).trans
    ((decodeMul _ _).trans (congrArg (Int.mul (decode3 (chiCode p 1 5))) (codeDecode p hp.out a))))

theorem jacobiNeg (a:Int) (n:Nat) (hn:OddN n) :
    decode3 (signedJacobiCode (Int.neg a) n)=Int.mul (decode3 (chiCode n 1 5)) (decode3 (signedJacobiCode a n)) := by
  apply Decidable.byContradiction
  intro bad
  let l:=cleanPrimeFactorsList n
  apply tableExists appendLaw (readNat l) l.length
  intro c hc;apply hc
  intro d tbl
  have prod:FGraph c d l.length n := factorProduct (oddNonzero hn) ▸ listProductFromTable l c d tbl
  have jNeg:=signedJacobiFromTable (Int.neg a) n c d tbl
  rw [negPos,negNeg] at jNeg
  apply checked
  intro _ rest
  apply rest
  intro _ law
  have h:=law (LegendreSignedNative.posPart a) (LegendreSignedNative.negPart a) c d l.length n (signedJacobiCode a n) (signedJacobiCode (Int.neg a) n)
    (chiCode n 1 5) (goodFromTable n c d hn tbl) prod (signedJacobiFromTable a n c d tbl) jNeg (chiGraph n 1 5)
  exact bad ((residueDecode h).trans (decodeMul _ _))

def primeTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)], p≠2→∀ a:Int,
  cleanLegendre p hp.out (Int.neg a)=Int.mul (decode3 (chiCode p 1 5)) (cleanLegendre p hp.out a)
def jacobiTarget : Prop := ∀ (a:Int) (n:Nat), OddN n→
  decode3 (signedJacobiCode (Int.neg a) n)=Int.mul (decode3 (chiCode n 1 5)) (decode3 (signedJacobiCode a n))
theorem primeProof : primeTarget := @primeNeg
theorem jacobiProof : jacobiTarget := jacobiNeg
end Peanlib.JacobiNegNative
#print axioms Peanlib.JacobiNegNative.checked
#print axioms Peanlib.JacobiNegNative.negPos
#print axioms Peanlib.JacobiNegNative.negNeg
#print axioms Peanlib.JacobiNegNative.primeNeg
#print axioms Peanlib.JacobiNegNative.jacobiNeg
#print axioms Peanlib.JacobiNegNative.primeProof
#print axioms Peanlib.JacobiNegNative.jacobiProof
