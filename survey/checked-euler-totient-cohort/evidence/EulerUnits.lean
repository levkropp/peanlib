import HostReplay
import EulerHost
import ZModPowerCoprimeSupport
namespace Peanlib.EulerUnits
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.EulerHost Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedCongr
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
private abbrev S : NatSplitCert := Replay_divext_auto_8023228f2c6e6f69.exportedNegative
private theorem zpowOnes (p n:Nat) : zpow p n (zone p)=zone p := by
  induction n with
  | zero => exact zpowZeroCF _ _
  | succ n ih => rw [zpowSuccCF,ih,zmulOneCF S]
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
private theorem unitCop (p:Nat) (hp:0<p) (a:zunits p) : CopPA p a.val.val := by
  intro d dp da
  have pp := (nDvdIff _ _).mp dp
  have aa := (nDvdIff _ _).mp da
  have prod : d ∣ a.val.val*a.inv.val := dvdComposes aa ⟨a.inv.val,rfl⟩
  have eq : (a.val.val*a.inv.val)%p=1%p := by
    have E := a.val_inv
    change zmul p a.val a.inv=zone p at E
    cases p with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ p => exact congrArg Fin.val E
  have rem := (dvdModStep (a.val.val*a.inv.val) hp pp).mpr prod
  rw [eq] at rem
  have one := (dvdModStep 1 hp pp).mp rem
  exact dvdEqual one ⟨d,(Nat.one_mul _).symm⟩
private theorem viaVal (p:Nat) (hp:0<p) (a:ZMod p) : zcast p a.val = a := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => exact (signedCastNatCF _ _).symm.trans (castRightInverseCF S _ a)
private theorem fromEuler (p:Nat) (hp:0<p) (a:ZMod p) (e:Nat.pow a.val (phiNat p)%p=1%p) : zpow p (phiNat p) a=zone p := by
  calc
    _=zpow p (phiNat p) (zcast p a.val):=congrArg (zpow p (phiNat p)) (viaVal p hp a).symm
    _=zcast p (Nat.pow a.val (phiNat p)):=zcastPowCF S _ _ _
    _=zcast p 1:=(natCastEqCF S _ _ _).mpr e
    _=zone p:=(signedCastNatCF p 1).symm.trans (zintOneCF p)
theorem exact_units {p:Nat} (a:zunits p) : zunitPow p (phiNat p) a=zunitOne p := by
  apply Units.ext
  change zpow p (phiNat p) a.val=zone p
  cases p with
  | zero => exact zpowZeroCF _ _
  | succ p =>
    apply Decidable.byContradiction
    intro deny
    apply Replay.exportedNegative
    intro app rest;apply rest;intro euler other
    let m:=p.succ
    have pos:0<m:=Nat.succ_pos _
    exact deny (fromEuler m pos a.val ((nModEqIff _ _ _).mp (euler m a.val.val (phiNat m) (Nat.pow a.val.val (phiNat m)) (unitCop m pos a) (totWitness app m) (powerWitness app _ _))))
end Peanlib.EulerUnits
#print axioms Peanlib.EulerUnits.exact_units
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.pow_totient
  let proof := `Peanlib.EulerUnits.exact_units
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax do deps:=deps.push ax
  logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
