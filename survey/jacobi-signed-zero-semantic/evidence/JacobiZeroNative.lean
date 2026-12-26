import JacobiZeroFormal
import JacobiSignedNative
namespace Peanlib.JacobiZeroNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev Common (a A n:Nat) := NEx fun p=>NPair (PrimePA p) (NPair (DvdGraphPA p n) (CongPA p a A))
abbrev ZeroLaw := ∀ a A c d n z b:Nat, GoodSigned c d n→JGraphSigned a A c d n z→ FGraph c d n b→
  NPair (CongPA 3 z 0→Common a A b) (Common a A b→CongPA 3 z 0)
theorem checked : NPair AppendLaw ZeroLaw := Peanlib.JacobiZeroLinks.exportedNegative

theorem decodeRemainderZero (z:Nat) : decode3 z=0 ↔ CongPA 3 z 0 := by
  constructor
  · intro h
    apply (nModEqIff _ _ _).mpr
    change z%3=0
    rcases digitThree z with e|e|e
    · exact e
    · unfold decode3 at h
      rw [e] at h
      exact False.elim ((show (1:Int)≠0 from by decide) h)
    · unfold decode3 at h
      rw [e] at h
      exact False.elim ((show (-1:Int)≠0 from by decide) h)
  · intro h
    exact (residueDecode h).trans rfl

theorem zeroCodeZeroDen (a:Int) : decode3 (signedJacobiCode a 0)=1 := by
  unfold signedJacobiCode
  rw [cleanFactorsZero]
  rfl

theorem codedZero (a:Int) (b:Nat) :
    decode3 (signedJacobiCode a b)=0 ↔ b≠0 ∧ Common (posPart a) (negPart a) b := by
  constructor
  · intro hz
    have hb : b≠0 := by
      intro h
      rw [h,zeroCodeZeroDen] at hz
      exact (show (1:Int)≠0 from by decide) hz
    refine ⟨hb,?_⟩
    intro reject
    let l:=cleanPrimeFactorsList b
    apply tableExists appendLaw (readNat l) l.length
    intro c hc;apply hc
    intro d tbl
    have prod : FGraph c d l.length b := (factorProduct hb) ▸ listProductFromTable l c d tbl
    apply checked
    intro _ law
    apply law (posPart a) (negPart a) c d l.length (signedJacobiCode a b) b
      (goodFromSignedTable b c d tbl) (signedJacobiFromTable a b c d tbl) prod
    intro go _
    exact go ((decodeRemainderZero _).mp hz) reject
  · intro h
    apply Decidable.byContradiction
    intro bad
    let l:=cleanPrimeFactorsList b
    apply tableExists appendLaw (readNat l) l.length
    intro c hc;apply hc
    intro d tbl
    have prod : FGraph c d l.length b := (factorProduct h.1) ▸ listProductFromTable l c d tbl
    apply checked
    intro _ law
    apply law (posPart a) (negPart a) c d l.length (signedJacobiCode a b) b
      (goodFromSignedTable b c d tbl) (signedJacobiFromTable a b c d tbl) prod
    intro _ go
    exact bad ((decodeRemainderZero _).mpr (go h.2))

def codedTarget : Prop := ∀ a:Int, ∀ b:Nat, decode3 (signedJacobiCode a b)=0 ↔ b≠0 ∧ Common (posPart a) (negPart a) b
theorem codedProof : codedTarget := codedZero
end Peanlib.JacobiZeroNative
#print axioms Peanlib.JacobiZeroNative.checked
#print axioms Peanlib.JacobiZeroNative.decodeRemainderZero
#print axioms Peanlib.JacobiZeroNative.zeroCodeZeroDen
#print axioms Peanlib.JacobiZeroNative.codedZero
#print axioms Peanlib.JacobiZeroNative.codedProof
