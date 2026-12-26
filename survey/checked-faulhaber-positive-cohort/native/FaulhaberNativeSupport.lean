import FaulhaberGraph
namespace Peanlib.FaulhaberNativeSupport
open Peanlib.FaulhaberGraph Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open Peanlib.RatPowerSupport Peanlib.RatPowerCrossSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem powNat (a n:Nat):rpow pcPow (rnat a) n=rnat (Nat.pow a n) := ratFields rfl (natOnePow n)
theorem powMinusOne (i:Nat):rpow pcPow (rint (-1)) i = rint (if i%2=0 then 1 else -1) := by
  apply ratFields
  · change Int.pow (Int.negOfNat 1) i = _
    rw [powNegOfNat,natOnePow]; rfl
  · exact natOnePow i
theorem scaledFraction (m i p q:Nat)(hi:i<m):
    frac (value ((facNat m/facNat i.succ)*p) ((facNat m/facNat i.succ)*q)) (facNat m)=frac (value p q) (facNat i.succ) := by
  let k:=facNat m/facNat i.succ
  apply divEqCross cross (natNZ (facPos _)) (natNZ (facPos _))
  change Int.mul (value (k*p) (k*q)) (Int.ofNat (facNat i.succ))=Int.mul (value p q) (Int.ofNat (facNat m))
  have e : value (k*p) (k*q)=Int.mul (value p q) (Int.ofNat k) := (congrArg₂ value (Nat.mul_comm k p) (Nat.mul_comm k q)).trans (scale k p q)
  rw [e,intMulAssoc]
  change Int.mul (value p q) (Int.ofNat (k*facNat i.succ))=_
  rw [Nat.mul_comm k, factorialQuot hi]
theorem mkBern {a b c d m i p q:Nat}(valid:Valid a b c d m)(hi:i<m)(ep:Entry a b i p)(eq:Entry c d i q):Bern i p q := by
  intro no; apply no a; intro no; apply no b; intro no; apply no c; intro no; apply no d; intro no
  apply no (fun j u w hj ep eq=> valid j u w (nleTo (Nat.le_trans (nleOf hj) hi)) ep eq)
  exact fun no=>no ep eq
theorem scaledBase {a b c d m F A B C D i:Nat}
    (cert:Cert)(hi:i<m)(valid:Valid a b c d m)(bp:Base a b m A B)(bn:Base c d m C D)(f:Fact m F):
    cleanBern i=frac (value (get A B i) (get C D i)) F := by
  have ep:=baseVal (bp i (get A B i) (nleTo hi) (cellRead _ _ _))
  have en:=baseVal (bn i (get C D i) (nleTo hi) (cellRead _ _ _))
  rw [ep,en,factVal f,scaledFraction m i _ _ hi]
  exact interp cert i _ _ (mkBern valid hi (cellRead _ _ _) (cellRead _ _ _))
theorem signMultiply (i p q D:Nat)(hd:0<D):
    rmul pc (rpow pcPow (rint (-1)) i) (frac (value p q) D) =
    frac (value (if i%2=0 then p else q) (if i%2=0 then q else p)) D := by
  rw [powMinusOne]
  by_cases e:i%2=0
  · rw [if_pos e,if_pos e,if_pos e,← oneFrac 1,mulRaw pc cross]
    change divSigned (Int.mul 1 (value p q)) (Int.mul 1 (Int.ofNat D))=_
    rw [intMulComm 1,intMulOne,intMulComm 1,intMulOne]
  · rw [if_neg e,if_neg e,if_neg e,← oneFrac (-1),mulRaw pc cross]
    change divSigned (Int.mul (Int.neg 1) (value p q)) (Int.mul 1 (Int.ofNat D))=_
    rw [intNegMul,intMulComm 1 (value p q),intMulOne,intMulComm 1 (Int.ofNat D),intMulOne]
    exact congrArg (fun z=>frac z D) (flip p q).symm
theorem signedBase (cert:Cert){m F SA SB SC SD:Nat}(h:SignedUniform m F SA SB SC SD)(i:Nat)(hi:i<m):
    cleanSignedBern i=frac (value (get SA SB i) (get SC SD i)) F := by
  apply Decidable.byContradiction; intro no; apply h; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro uniform rest; apply rest; intro swP rest; apply rest; intro swN _
  apply uniform; intro a ha; apply ha; intro b hb; apply hb; intro c hc; apply hc; intro d hd; apply hd; intro valid rest; apply rest; intro bp rest; apply rest; intro bn rest; apply rest; intro hf _
  apply no
  unfold cleanSignedBern
  rw [scaledBase cert hi valid bp bn hf]
  have eP := swapRead (swP i (get SA SB i) (nleTo hi) (cellRead _ _ _))
  have eN := swapRead (swN i (get SC SD i) (nleTo hi) (cellRead _ _ _))
  rw [eP,eN]
  exact signMultiply i _ _ F (factVal hf ▸ facPos m)
end Peanlib.FaulhaberNativeSupport
#print axioms Peanlib.FaulhaberNativeSupport.powNat
#print axioms Peanlib.FaulhaberNativeSupport.powMinusOne
#print axioms Peanlib.FaulhaberNativeSupport.scaledFraction
#print axioms Peanlib.FaulhaberNativeSupport.scaledBase
#print axioms Peanlib.FaulhaberNativeSupport.signMultiply
#print axioms Peanlib.FaulhaberNativeSupport.signedBase
