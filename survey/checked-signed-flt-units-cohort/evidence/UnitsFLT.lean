import HostReplay
import PowerView
import ZModPowerCoprimeSupport
import Mathlib.FieldTheory.Finite.Basic
namespace Peanlib.SignedFLTUnits
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedCongr
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
private abbrev S : NatSplitCert := Replay_divext_auto_8023228f2c6e6f69.exportedNegative
private theorem zmodStable (p:Nat) (a b:ZMod p) : (¬¬(a=b)) → a=b := by
  intro h
  apply zoutInjectiveCF a b
  apply Decidable.byContradiction
  intro deny
  exact h (fun e=>deny (congrArg (zout p) e))
private theorem positive {p:Nat} (hp:factorPrime p) : 0<p := Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)
private theorem viaVal (p:Nat) (hp:0<p) (a:ZMod p) : zcast p a.val = a := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => exact (signedCastNatCF _ _).symm.trans (castRightInverseCF S _ a)
private theorem valSmall (p:Nat) (hp:0<p) (a:ZMod p) : a.val<p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => exact a.isLt
private theorem fltFrom (p:Nat) (hp:factorPrime p) (a:ZMod p) (e:Nat.pow a.val p%p=a.val%p) : zpow p p a=a := by
  have v := viaVal p (positive hp) a
  calc
    zpow p p a = zpow p p (zcast p a.val) := congrArg (zpow p p) v.symm
    _ = zcast p (Nat.pow a.val p) := zcastPowCF S _ _ _
    _ = zcast p a.val := (natCastEqCF S _ _ _).mpr e
    _ = a := v
private theorem coprimeVal (p:Nat) (hp:factorPrime p) (a:ZMod p) (ha:a≠zzero p) : Nat.gcd a.val p=1 := by
  have v := viaVal p (positive hp) a
  apply Decidable.byContradiction
  intro hn
  have D : p ∣ a.val := (primeGcdDvdCF p a.val hp).mpr hn
  have E : zcast p a.val=zzero p := by
    rw [←signedCastNatCF,←zintZeroCF]
    exact (signedCastEqCF S p _ _).mpr (congrArg Int.ofNat (((dvdMod _ _).mp D).trans ((dvdMod _ _).mp (dvdToZero p)).symm))
  exact ha (v.symm.trans E)
private theorem fltOneFrom (p:Nat) (hp:factorPrime p) (a:ZMod p) (e:Nat.pow a.val (p-1)%p=1%p) : zpow p (p-1) a=zone p := by
  have v:=viaVal p (positive hp) a
  calc
    zpow p (p-1) a = zpow p (p-1) (zcast p a.val) := congrArg (zpow p (p-1)) v.symm
    _ = zcast p (Nat.pow a.val (p-1)) := zcastPowCF S _ _ _
    _ = zcast p 1 := (natCastEqCF S _ _ _).mpr e
    _ = zone p := (signedCastNatCF p 1).symm.trans (zintOneCF p)
theorem zmod_flt {p:Nat} [hp:Fact (factorPrime p)] (a:ZMod p) : zpow p p a=a := by
  apply zmodStable p; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt other
  exact deny (fltFrom p hp.out a ((nModEqIff _ _ _).mp (flt p (primePAFromValue _ hp.out) a.val (Nat.pow a.val p) (powerWitness app a.val p))))
theorem zmod_flt_one {p:Nat} [hp:Fact (factorPrime p)] {a:ZMod p} (ha:a≠zzero p) : zpow p (p-1) a=zone p := by
  apply zmodStable p; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  have h := law p a.val (p-1) (Nat.pow a.val (p-1)) (primePAFromValue _ hp.out) ((nCoprimeIff _ _).mpr (coprimeVal p hp.out a ha)) ((nsubIff _ _ _).mpr rfl) (powerWitness app a.val (p-1))
  exact deny (fltOneFrom p hp.out a ((nModEqIff _ _ _).mp h))
theorem int_flt {p:Nat} (hp:factorPrime p) (a:Int) : Int.ModEq (p:Int) (Int.pow a p) a := by
  apply stableModEq; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt other
  let z:=zint p a
  have h:=fltFrom p hp z ((nModEqIff _ _ _).mp (flt p (primePAFromValue _ hp) z.val (Nat.pow z.val p) (powerWitness app z.val p)))
  exact deny ((signedCastEqCF S p _ _).mp ((zintPowCF S p a p).trans h))
private theorem modeqDvdSub (p:Nat) (a b:Int) (h:Int.ModEq (p:Int) a b) : (p:Int)∣a-b := by
  have raw := (modEqBridge (natCode p) (encode a) (encode b) (natCode_correct p) (decode_encode a) (decode_encode b)).mpr h
  obtain ⟨t,e⟩ := (rawCongrDecode (natCode p) (encode a) (encode b)).mp ((negCongrIff _ _ _).mp raw)
  rw [decode_encode a,decode_encode b,natCode_correct] at e
  refine ⟨t,?_⟩
  rw [e]
  exact Peanlib.SignedMagnitude.addSubCancelCF b ((p:Int)*t)
theorem int_flt_dvd {p:Nat} (hp:factorPrime p) (a:Int) : (p:Int) ∣ Int.pow a p-a := by
  apply stableDvd; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt other
  let z:=zint p a
  have h:=fltFrom p hp z ((nModEqIff _ _ _).mp (flt p (primePAFromValue _ hp) z.val (Nat.pow z.val p) (powerWitness app z.val p)))
  exact deny (modeqDvdSub p _ _ ((signedCastEqCF S p _ _).mp ((zintPowCF S p a p).trans h)))
private theorem zpowAdd (p m n:Nat) (a:ZMod p) : zpow p (m+n) a=zmul p (zpow p m a) (zpow p n a) := by
  induction n with
  | zero => rw [Nat.add_zero,zpowZeroCF,zmulOneCF S]
  | succ n ih => rw [Nat.add_succ,zpowSuccCF,zpowSuccCF,ih,zmulAssocCF S]
private theorem zpowMul (p m n:Nat) (a:ZMod p) : zpow p (m*n) a=zpow p n (zpow p m a) := by
  induction n with
  | zero => rw [Nat.mul_zero,zpowZeroCF,zpowZeroCF]
  | succ n ih => rw [Nat.mul_succ,zpowAdd,ih,zpowSuccCF]
private theorem zpowIteration (p:Nat) (a:ZMod p) (h:zpow p p a=a) (n:Nat) : zpow p (Nat.pow p n) a=a := by
  induction n with
  | zero => change zpow p (0+1) a=a; rw [zpowSuccCF,zpowZeroCF,zoneMulCF S]
  | succ n ih => change zpow p (Nat.pow p n*p) a=a;rw [zpowMul,ih,h]
theorem zmod_flt_iter {p:Nat} [hp:Fact (factorPrime p)] {n:Nat} (a:ZMod p) : zpow p (Nat.pow p n) a=a := by
  apply zmodStable p; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt other
  exact deny (zpowIteration p a (fltFrom p hp.out a ((nModEqIff _ _ _).mp (flt p (primePAFromValue _ hp.out) a.val (Nat.pow a.val p) (powerWitness app a.val p)))) n)
private theorem zmulZero {p:Nat} (hp:0<p) (a:ZMod p) : zmul p a (zzero p)=zzero p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => apply Fin.ext; change (a.val*0)%p.succ=0;rw [Nat.mul_zero];exact (dvdMod _ _).mp (dvdToZero _)
private theorem zaddZeros {p:Nat} (hp:0<p) : zadd p (zzero p) (zzero p)=zzero p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => apply Fin.ext;change (0+0)%p.succ=0;exact (dvdMod _ _).mp (dvdToZero _)
private theorem oneNeZero (p:Nat) (hp:factorPrime p) : zone p≠zzero p := by
  intro h
  exact (Nat.ne_of_gt (factorPrimeLower p hp)) ((zmodOneZeroCF S p).mp h)
private theorem fromBezout {p:Nat} (hp:factorPrime p) (a:Int) (h:∃ u v : Int,u*a+v*(p:Int)=1) : zint p a≠zzero p := by
  intro zero
  obtain ⟨u,v,e⟩:=h
  have pp := positive hp
  have pi : zint p (p:Int)=zzero p := (signedCastDvdCF S _ _).mpr ⟨1,(intMulOneCF _).symm⟩
  have E:=congrArg (zint p) e
  rw [zintAddCF S,zintMulCF S,zintMulCF S,zero,pi,zmulZero pp,zmulZero pp,zaddZeros pp,zintOneCF] at E
  exact oneNeZero p hp E.symm
theorem int_flt_one {p:Nat} (hp:factorPrime p) {a:Int} (ha:∃ u v : Int,u*a+v*(p:Int)=1) : Int.ModEq (p:Int) (Int.pow a (p-1)) 1 := by
  apply stableModEq; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  let z:=zint p a
  have h := law p z.val (p-1) (Nat.pow z.val (p-1)) (primePAFromValue _ hp) ((nCoprimeIff _ _).mpr (coprimeVal p hp z (fromBezout hp a ha))) ((nsubIff _ _ _).mpr rfl) (powerWitness app z.val (p-1))
  exact deny ((signedCastEqCF S p _ _).mp ((zintPowCF S p a (p-1)).trans ((fltOneFrom p hp z ((nModEqIff _ _ _).mp h)).trans (zintOneCF p).symm)))
theorem int_flt_one_dvd {p:Nat} (hp:factorPrime p) {a:Int} (ha:∃ u v : Int,u*a+v*(p:Int)=1) : (p:Int) ∣ Int.pow a (p-1)-1 := by
  apply stableDvd; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  let z:=zint p a
  have h := law p z.val (p-1) (Nat.pow z.val (p-1)) (primePAFromValue _ hp) ((nCoprimeIff _ _).mpr (coprimeVal p hp z (fromBezout hp a ha))) ((nsubIff _ _ _).mpr rfl) (powerWitness app z.val (p-1))
  exact deny (modeqDvdSub p _ _ ((signedCastEqCF S p _ _).mp ((zintPowCF S p a (p-1)).trans ((fltOneFrom p hp z ((nModEqIff _ _ _).mp h)).trans (zintOneCF p).symm))))
private theorem zeroPowPrimePred (p:Nat) (hp:factorPrime p) : zpow p (p-1) (zzero p)=zzero p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (positive hp))
  | succ p => cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ (factorPrimeLower _ hp))
    | succ p => change zpow p.succ.succ p.succ (zzero _) = zzero _;rw [zpowSuccCF];exact zmulZero (Nat.succ_pos _) _
theorem zmod_flt_cond {p:Nat} [hp:Fact (factorPrime p)] (a:ZMod p) : zpow p (p-1) a = if a≠zzero p then zone p else zzero p := by
  by_cases ha:a=zzero p
  · rw [if_neg (fun h=>h ha),ha];exact zeroPowPrimePred p hp.out
  · rw [if_pos ha]
    apply zmodStable p; intro deny; apply Replay.exportedNegative
    intro app rest; apply rest; intro flt rest; apply rest; intro law other
    have h := law p a.val (p-1) (Nat.pow a.val (p-1)) (primePAFromValue _ hp.out) ((nCoprimeIff _ _).mpr (coprimeVal p hp.out a ha)) ((nsubIff _ _ _).mpr rfl) (powerWitness app a.val (p-1))
    exact deny (fltOneFrom p hp.out a ((nModEqIff _ _ _).mp h))
private theorem zpowOnes (p n:Nat) : zpow p n (zone p)=zone p := by
  induction n with
  | zero => exact zpowZeroCF _ _
  | succ n ih => rw [zpowSuccCF,ih,zmulOneCF S]
private theorem zpowZeros {p n:Nat} (hp:0<p) (hn:0<n) : zpow p n (zzero p)=zzero p := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n => rw [zpowSuccCF];exact zmulZero hp _
private theorem exponentPeriod {p x y:Nat} (hp:factorPrime p) (h:p-1∣x-y) (hxy:y≤x) (hy:0<y) (a:ZMod p) (fltOne:a≠zzero p→zpow p (p-1) a=zone p) : zpow p x a=zpow p y a := by
  by_cases hz:a=zzero p
  · rw [hz,zpowZeros (positive hp) (Nat.lt_of_lt_of_le hy hxy),zpowZeros (positive hp) hy]
  · obtain ⟨k,e⟩:=h
    calc
      zpow p x a = zpow p ((x-y)+y) a := congrArg (fun n=>zpow p n a) ((Nat.add_comm _ _).trans (Peanlib.Compare.addSub hxy)).symm
      _ = zmul p (zpow p (x-y) a) (zpow p y a) := zpowAdd _ _ _ _
      _ = zmul p (zpow p ((p-1)*k) a) (zpow p y a) := congrArg (fun n=>zmul p (zpow p n a) (zpow p y a)) e
      _ = zmul p (zpow p k (zpow p (p-1) a)) (zpow p y a) := congrArg (fun z=>zmul p z (zpow p y a)) (zpowMul _ _ _ _)
      _ = zpow p y a := by rw [fltOne hz,zpowOnes,zoneMulCF S]
theorem int_flt_period {p x y:Nat} (hp:factorPrime p) (h:p-1∣x-y) (hxy:y≤x) (hy:0<y) (a:Int) : Int.ModEq (p:Int) (Int.pow a x) (Int.pow a y) := by
  apply stableModEq; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  let z:=zint p a
  have F : z≠zzero p→zpow p (p-1) z=zone p := by
    intro hz
    have h := law p z.val (p-1) (Nat.pow z.val (p-1)) (primePAFromValue _ hp) ((nCoprimeIff _ _).mpr (coprimeVal p hp z hz)) ((nsubIff _ _ _).mpr rfl) (powerWitness app z.val (p-1))
    exact fltOneFrom p hp z ((nModEqIff _ _ _).mp h)
  exact deny ((signedCastEqCF S p _ _).mp ((zintPowCF S p a x).trans ((exponentPeriod hp h hxy hy z F).trans (zintPowCF S p a y).symm)))

private theorem zmulCross (p:Nat) (a b c d:ZMod p) : zmul p (zmul p a b) (zmul p c d)=zmul p (zmul p a c) (zmul p b d) := by
  calc
    _ = zmul p a (zmul p b (zmul p c d)) := zmulAssocCF S _ _ _ _
    _ = zmul p a (zmul p (zmul p b c) d) := congrArg (zmul p a) (zmulAssocCF S _ _ _ _).symm
    _ = zmul p a (zmul p (zmul p c b) d) := congrArg (fun x=>zmul p a (zmul p x d)) (zmulCommCF _ _ _)
    _ = zmul p a (zmul p c (zmul p b d)) := congrArg (zmul p a) (zmulAssocCF S _ _ _ _)
    _ = _ := (zmulAssocCF S _ _ _ _).symm
private theorem zpowMulDist (p n:Nat) (a b:ZMod p) : zpow p n (zmul p a b)=zmul p (zpow p n a) (zpow p n b) := by
  induction n with
  | zero => rw [zpowZeroCF,zpowZeroCF,zpowZeroCF,zmulOneCF S]
  | succ n ih => rw [zpowSuccCF,zpowSuccCF,zpowSuccCF,ih,zmulCross]
abbrev zunits (p:Nat) := @Units (ZMod p) (zmonoid p)
def zunitOne (p:Nat) : zunits p := @One.one (zunits p) (@Units.instOne (ZMod p) (zmonoid p))
def zunitPow (p n:Nat) (a:zunits p) : zunits p where
  val := zpow p n a.val
  inv := zpow p n a.inv
  val_inv := (zpowMulDist p n a.val a.inv).symm.trans ((congrArg (zpow p n) a.val_inv).trans (zpowOnes p n))
  inv_val := (zpowMulDist p n a.inv a.val).symm.trans ((congrArg (zpow p n) a.inv_val).trans (zpowOnes p n))
private theorem unitNonzero (p:Nat) (hp:factorPrime p) (a:zunits p) : a.val≠zzero p := by
  intro h
  have E:=a.inv_val
  change zmul p a.inv a.val=zone p at E
  rw [h,zmulZero (positive hp)] at E
  exact oneNeZero p hp E.symm
theorem zmod_units_flt (p:Nat) [hp:Fact (factorPrime p)] (a:zunits p) : zunitPow p (p-1) a=zunitOne p := by
  apply Units.ext
  change zpow p (p-1) a.val=zone p
  apply zmodStable p; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro flt rest; apply rest; intro law other
  have h := law p a.val.val (p-1) (Nat.pow a.val.val (p-1)) (primePAFromValue _ hp.out) ((nCoprimeIff _ _).mpr (coprimeVal p hp.out a.val (unitNonzero p hp.out a))) ((nsubIff _ _ _).mpr rfl) (powerWitness app a.val.val (p-1))
  exact deny (fltOneFrom p hp.out a.val ((nModEqIff _ _ _).mp h))
end Peanlib.SignedFLTUnits
#print axioms Peanlib.SignedFLTUnits.zmod_units_flt
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.units_pow_card_sub_one_eq_one
  let proof := `Peanlib.SignedFLTUnits.zmod_units_flt
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax do deps:=deps.push ax
  logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
