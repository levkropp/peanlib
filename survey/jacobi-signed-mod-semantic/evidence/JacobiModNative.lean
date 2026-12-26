import JacobiModFormal
import JacobiSignedNative
namespace Peanlib.JacobiModNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev SCong (p a A b B:Nat) := CongPA p (a+B) (b+A)
abbrev RowLaw := ∀ p a A b B x y:Nat, SCong p a A b B→PrimePA p→SignedRow p a A x→SignedRow p b B y→x=y
abbrev ProductLaw := ∀ a A b B c d n v x y:Nat, GoodSigned c d n→FGraph c d n v→SCong v a A b B→
  JGraphSigned a A c d n x→JGraphSigned b B c d n y→x=y
theorem checked : NPair AppendLaw (NPair RowLaw ProductLaw) := Peanlib.JacobiModLinks.exportedNegative

abbrev CongInt (p:Nat) (a b:Int) := SCong p (posPart a) (negPart a) (posPart b) (negPart b)

theorem legendreCodeCong (p:Nat) (hp:factorPrime p) (a b:Int) (h:CongInt p a b) : code p a=code p b := by
  apply Decidable.byContradiction
  intro bad
  apply checked
  intro _ rest
  apply rest
  intro law _
  exact bad (law p (posPart a) (negPart a) (posPart b) (negPart b) (code p a) (code p b)
    h (primePAFromValue p hp) (signedRow p hp a) (signedRow p hp b))

theorem legendreCong (p:Nat) [hp:Fact (factorPrime p)] (a b:Int) (h:CongInt p a b) :
    cleanLegendre p hp.out a=cleanLegendre p hp.out b :=
  (codeDecode p hp.out a).symm.trans ((congrArg decode3 (legendreCodeCong p hp.out a b h)).trans (codeDecode p hp.out b))

theorem jacobiCodeCong (p:Nat) (a b:Int) (h:CongInt p a b) : signedJacobiCode a p=signedJacobiCode b p := by
  by_cases hp:p=0
  · rw [hp]
    unfold signedJacobiCode
    rw [cleanFactorsZero]
    rfl
  · apply Decidable.byContradiction
    intro bad
    let l:=cleanPrimeFactorsList p
    apply tableExists appendLaw (readNat l) l.length
    intro c hc;apply hc
    intro d tbl
    have prod : FGraph c d l.length p := (factorProduct hp) ▸ listProductFromTable l c d tbl
    apply checked
    intro _ rest
    apply rest
    intro _ law
    exact bad (law (posPart a) (negPart a) (posPart b) (negPart b) c d l.length p
      (signedJacobiCode a p) (signedJacobiCode b p)
      (goodFromSignedTable p c d tbl) prod h (signedJacobiFromTable a p c d tbl) (signedJacobiFromTable b p c d tbl))

theorem jacobiCong (p:Nat) (a b:Int) (h:CongInt p a b) : decode3 (signedJacobiCode a p)=decode3 (signedJacobiCode b p) :=
  congrArg decode3 (jacobiCodeCong p a b h)

def codedLegendreTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a b:Int), CongInt p a b→
  cleanLegendre p hp.out a=cleanLegendre p hp.out b
theorem codedLegendreProof : codedLegendreTarget := @legendreCong

def codedJacobiTarget : Prop := ∀ (p:Nat) (a b:Int), CongInt p a b→
  decode3 (signedJacobiCode a p)=decode3 (signedJacobiCode b p)
theorem codedJacobiProof : codedJacobiTarget := jacobiCong
end Peanlib.JacobiModNative
#print axioms Peanlib.JacobiModNative.checked
#print axioms Peanlib.JacobiModNative.legendreCodeCong
#print axioms Peanlib.JacobiModNative.legendreCong
#print axioms Peanlib.JacobiModNative.jacobiCodeCong
#print axioms Peanlib.JacobiModNative.jacobiCong
#print axioms Peanlib.JacobiModNative.codedLegendreProof
#print axioms Peanlib.JacobiModNative.codedJacobiProof
