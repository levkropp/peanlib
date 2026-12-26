import FaulhaberNativeSupport
namespace Peanlib.FaulhaberNativeExactSupport
open Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open Peanlib.RatPowerSupport Peanlib.RatPowerCrossSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem mulFracNatRight (p q d c:Nat):rmul pc (frac (value p q) d) (rnat c)=frac (value (p*c) (q*c)) d := by
  rw [natFrac c,mulRaw pc cross]
  change divSigned (Int.mul (value p q) (Int.ofNat c)) (Int.mul (Int.ofNat d) 1)=_
  rw [intMulOne]
  exact congrArg (fun z=>frac z d) (scale c p q).symm
theorem divFracNat (z:Int)(d m:Nat):rdiv pc (frac z d) (rnat m)=frac z (d*m) := by
  rw [natFrac m,divRaw pc cross]
  change divSigned (Int.mul z 1) (Int.mul (Int.ofNat d) (Int.ofNat m)) =_
  rw [intMulOne]; rfl
theorem signedUniformDen {m F SA SB SC SD:Nat}(h:SignedUniform m F SA SB SC SD):F=facNat m := by
  apply Decidable.byContradiction; intro no; apply h; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro uniform _
  apply uniform; intro a ha; apply ha; intro b hb; apply hb; intro c hc; apply hc; intro d hd; apply hd; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro hf _
  exact no (factVal hf)
theorem polyTermR (cert:Cert){m F SA SB SC SD:Nat}(h:SignedUniform m F SA SB SC SD)(n i:Nat)(hi:i<m):
    rdiv pc (rmul pc (rmul pc (cleanSignedBern i) (rnat (Nat.choose m i))) (rpow pcPow (rnat n) (m-i))) (rnat m)=
    frac (value (polyNative SA SB m n i) (polyNative SC SD m n i)) (F*m) := by
  rw [signedBase cert h i hi,chooseNative,powNat,mulFracNatRight,mulFracNatRight,divFracNat]; rfl
theorem polyRH (cert:Cert){m F SA SB SC SD:Nat}(h:SignedUniform m F SA SB SC SD)(n:Nat):
    cleanRange m (fun i=>rdiv pc (rmul pc (rmul pc (cleanSignedBern i) (rnat (Nat.choose m i))) (rpow pcPow (rnat n) (m-i))) (rnat m))=
    frac (value (sumTo (polyNative SA SB m n) m) (sumTo (polyNative SC SD m n) m)) (F*m) := by
  let f:=fun k:Nat=>rdiv pc (rmul pc (rmul pc (cleanSignedBern k) (rnat (Nat.choose m k))) (rpow pcPow (rnat n) (m-k))) (rnat m)
  rw [← finRangeSum m f]
  change (((Fin.foldr.loop m (fun k xs=>k::xs) m (Nat.le_refl _) []).map (fun k:Fin m=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin m,k.val<m→ f k.val=frac (value (polyNative SA SB m n k.val) (polyNative SC SD m n k.val)) (F*m) := fun k hk=>polyTermR cert h n k.val hk
  have z : ((([]:List (Fin m)).map (fun k:Fin m=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) (F*m) := (zeroNum _).symm
  rw [genFold m (F*m) (polyNative SA SB m n) (polyNative SC SD m n) (fun k:Fin m=>f k.val) m (Nat.le_refl _) hp [] 0 0 z,Nat.add_zero,Nat.add_zero]
theorem sumZeros (n:Nat):sumTo (fun _=>0) n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumTo,ih]
theorem powerLH (n p:Nat):cleanFaulhaberL n p=rnat (sumTo (fun i=>Nat.pow i p) n) := by
  unfold cleanFaulhaberL
  let f:=fun i:Nat=>rpow pcPow (rnat i) p
  rw [← finRangeSum n f]
  change (((Fin.foldr.loop n (fun k xs=>k::xs) n (Nat.le_refl _) []).map (fun k:Fin n=>f k.val)).foldr (radd ac) rzero)=_
  have h:∀ k:Fin n,k.val<n→f k.val=frac (value (Nat.pow k.val p) 0) 1 := by
    intro k hk; unfold f; rw [powNat,pos]; exact natFrac _
  have z : ((([]:List (Fin n)).map (fun k:Fin n=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) 1 := (zeroNum _).symm
  rw [genFold n 1 (fun i=>Nat.pow i p) (fun _=>0) (fun k:Fin n=>f k.val) n (Nat.le_refl _) h [] 0 0 z,Nat.add_zero,Nat.add_zero,sumZeros,pos,oneFrac]; rfl
theorem scaleFinal {m F X Y S:Nat}(hm:0<m)(hF:0<F)(eqn:X=Y+(m*F)*S):frac (value X Y) (F*m)=rnat S := by
  have hv:value X Y=Int.ofNat ((m*F)*S) := ((RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr ((Nat.add_zero _).trans eqn)).trans (pos _)
  rw [hv,natFrac]
  apply divEqCross cross (natNZ (Nat.mul_pos hF hm)) (natNZ Nat.zero_lt_one)
  change Int.mul (Int.ofNat ((m*F)*S)) 1=Int.mul (Int.ofNat S) (Int.ofNat (F*m))
  rw [intMulOne]
  apply congrArg Int.ofNat
  rw [Nat.mul_comm (m*F) S,Nat.mul_comm m F]
theorem ratNatSucc (p:Nat):radd ac (rnat p) rone=rnat p.succ := by
  change radd ac (rnat p) (rnat 1)=_
  rw [natFrac p,natFrac 1,addFrac,natFrac p.succ]
  rfl
theorem exactFromPA (cert:Cert)(faul:FaulhaberCert)(n p:Nat):cleanFaulhaberL n p=cleanFaulhaberR n p := by
  apply Decidable.byContradiction; intro no; apply faul p
  intro F hF; apply hF; intro SA hSA; apply hSA; intro SB hSB; apply hSB; intro SC hSC; apply hSC; intro SD hSD; apply hSD; intro uniform rest
  apply rest n; intro X hX; apply hX; intro Y hY; apply hY; intro S hS; apply hS; intro hp rest; apply rest; intro hn rest; apply rest; intro hpow eqn
  apply no
  have e1:=polyVal hp; have e2:=polyVal hn; have e3:=powerSumVal hpow
  unfold cleanFaulhaberR
  rw [ratNatSucc]
  rw [powerLH,polyRH cert uniform,← e1,← e2,← e3]
  exact (scaleFinal (Nat.succ_pos _) (Eq.mpr (congrArg (fun v=>0<v) (signedUniformDen uniform)) (facPos _)) eqn).symm
end Peanlib.FaulhaberNativeExactSupport
#print axioms Peanlib.FaulhaberNativeExactSupport.mulFracNatRight
#print axioms Peanlib.FaulhaberNativeExactSupport.polyTermR
#print axioms Peanlib.FaulhaberNativeExactSupport.polyRH
#print axioms Peanlib.FaulhaberNativeExactSupport.powerLH
#print axioms Peanlib.FaulhaberNativeExactSupport.scaleFinal
#print axioms Peanlib.FaulhaberNativeExactSupport.exactFromPA
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.defnInfo a):=env.find? `bernoulli | throwError "actual definition absent"
  let some (.defnInfo b):=env.find? `Peanlib.FaulhaberGraph.cleanSignedBern | throwError "clean definition absent"
  let .ok true := Kernel.isDefEq env {} a.value b.value | throwError "actual signed Bernoulli definition is not kernel-defeq"
  let some (.thmInfo raw):=env.find? `sum_range_pow | throwError "missing raw theorem"
  let some (.thmInfo saved):=env.find? `Peanlib.FaulhaberNativeExactSupport.exactFromPA | throwError "missing saved type"
  let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
  let .ok true := Kernel.isDefEq env {} raw.type t | throwError "full original type not kernel-defeq: {← ppExpr raw.type} vs {← ppExpr t}"
  logInfo "actual signed Bernoulli and full sum_range_pow original type kernel-defeq"
