import JacobiDenomFormal
import JacobiSignedNative
namespace Peanlib.JacobiDenomNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev DenominatorLaw := ∀ a A m c d e f C D n k u v x y z:Nat,
  GoodSigned c d n→GoodSigned e f m→GoodSigned C D k→
  FGraph c d n u→FGraph e f m v→FGraph C D k (u*v)→
  JGraphSigned a A c d n x→JGraphSigned a A e f m y→JGraphSigned a A C D k z→z=x*y
theorem checked : NPair AppendLaw DenominatorLaw := Peanlib.JacobiDenomLinks.exportedNegative
theorem mulNonzero (u v:Nat) (hu:u≠0) (hv:v≠0) : u*v≠0 := by
  cases u with
  | zero => exact False.elim (hu rfl)
  | succ u =>
    cases v with
    | zero => exact False.elim (hv rfl)
    | succ v =>
      intro e
      change (u.succ * v + u).succ=0 at e
      exact Nat.noConfusion e

theorem denominatorCodeMul (a:Int) (u v:Nat) (hu:u≠0) (hv:v≠0) :
    signedJacobiCode a (u*v)=signedJacobiCode a u * signedJacobiCode a v := by
  apply Decidable.byContradiction
  intro bad
  let lu:=cleanPrimeFactorsList u
  let lv:=cleanPrimeFactorsList v
  let lw:=cleanPrimeFactorsList (u*v)
  apply tableExists appendLaw (readNat lu) lu.length
  intro c hc;apply hc
  intro d tu
  apply tableExists appendLaw (readNat lv) lv.length
  intro e he;apply he
  intro f tv
  apply tableExists appendLaw (readNat lw) lw.length
  intro C hC;apply hC
  intro D tw
  have pu:FGraph c d lu.length u := (factorProduct hu) ▸ listProductFromTable lu c d tu
  have pv:FGraph e f lv.length v := (factorProduct hv) ▸ listProductFromTable lv e f tv
  have pw:FGraph C D lw.length (u*v) := (factorProduct (mulNonzero u v hu hv)) ▸ listProductFromTable lw C D tw
  apply checked
  intro _ law
  exact bad (law (posPart a) (negPart a) lv.length c d e f C D lu.length lw.length u v
    (signedJacobiCode a u) (signedJacobiCode a v) (signedJacobiCode a (u*v))
    (goodFromSignedTable u c d tu) (goodFromSignedTable v e f tv) (goodFromSignedTable (u*v) C D tw) pu pv pw
    (signedJacobiFromTable a u c d tu) (signedJacobiFromTable a v e f tv) (signedJacobiFromTable a (u*v) C D tw))

theorem denominatorMul (a:Int) (u v:Nat) (hu:u≠0) (hv:v≠0) :
  decode3 (signedJacobiCode a (u*v))=Int.mul (decode3 (signedJacobiCode a u)) (decode3 (signedJacobiCode a v)) :=
  (congrArg decode3 (denominatorCodeMul a u v hu hv)).trans (decodeMul _ _)

def codedTarget : Prop := ∀ (a:Int) (u v:Nat), u≠0→v≠0→
  decode3 (signedJacobiCode a (u*v))=Int.mul (decode3 (signedJacobiCode a u)) (decode3 (signedJacobiCode a v))
theorem codedProof : codedTarget := denominatorMul
end Peanlib.JacobiDenomNative
#print axioms Peanlib.JacobiDenomNative.checked
#print axioms Peanlib.JacobiDenomNative.mulNonzero
#print axioms Peanlib.JacobiDenomNative.denominatorCodeMul
#print axioms Peanlib.JacobiDenomNative.denominatorMul
#print axioms Peanlib.JacobiDenomNative.codedProof
