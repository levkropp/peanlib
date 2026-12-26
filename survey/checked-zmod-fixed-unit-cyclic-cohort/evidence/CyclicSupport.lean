import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.LucasPrimality
import ZModPowerCoprimeSupport
import IntUnitSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicSupport
open Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.IntUnit Peanlib.Compare Peanlib.SignedDiv Peanlib.SignedBits
abbrev splitCert : NatSplitCert := Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem mulFour (n:Nat) (a b c d:ZMod n) : zmul n (zmul n a b) (zmul n c d)=zmul n (zmul n a c) (zmul n b d) := by
  calc
    _ = zmul n a (zmul n b (zmul n c d)) := zmulAssocCF splitCert n _ _ _
    _ = zmul n a (zmul n (zmul n b c) d) := congrArg (zmul n a) (zmulAssocCF splitCert n _ _ _).symm
    _ = zmul n a (zmul n (zmul n c b) d) := congrArg (fun t=>zmul n a (zmul n t d)) (zmulCommCF n b c)
    _ = zmul n a (zmul n c (zmul n b d)) := congrArg (zmul n a) (zmulAssocCF splitCert n _ _ _)
    _ = _ := (zmulAssocCF splitCert n _ _ _).symm

theorem unitPowerInv (n:Nat) (a b:ZMod n) (h:zmul n a b=zone n) (k:Nat) : zmul n (zpow n k a) (zpow n k b)=zone n := by
  induction k with
  | zero => rw [zpowZeroCF,zpowZeroCF];exact zmulOneCF splitCert n _
  | succ k ih => rw [zpowSuccCF,zpowSuccCF,mulFour,ih,h];exact zmulOneCF splitCert n _
def uNatPow (n k:Nat) (a:zunits n) : zunits n :=
  ⟨zpow n k a.val,zpow n k a.inv,unitPowerInv n _ _ a.val_inv k,unitPowerInv n _ _ a.inv_val k⟩
def swap (n:Nat) (a:zunits n) : zunits n := ⟨a.inv,a.val,a.inv_val,a.val_inv⟩
def uIntPow (n:Nat) (a:zunits n) : Int → zunits n
  | Int.ofNat k => uNatPow n k a
  | Int.negSucc k => swap n (uNatPow n k.succ a)
def cleanUnitPow (n:Nat) : Pow (zunits n) Int := ⟨uIntPow n⟩
def cleanCyclic (n:Nat) : Prop := @IsCyclic (zunits n) (cleanUnitPow n)

theorem unitExt {n:Nat} {a b:zunits n} (h:a.val=b.val) : a=b := by
  cases a with | mk a v av va =>
  cases b with | mk b w bw wb =>
    change a=b at h
    subst b
    have k:v=w:=by
      calc
        v = zmul n v (zone n) := (zmulOneCF splitCert n v).symm
        _ = zmul n v (zmul n a w) := congrArg (zmul n v) bw.symm
        _ = zmul n (zmul n v a) w := (zmulAssocCF splitCert n _ _ _).symm
        _ = zmul n (zone n) w := congrArg (fun t=>zmul n t w) va
        _ = w := zoneMulCF splitCert n _
    subst w;rfl
end Peanlib.CyclicSupport
#print axioms Peanlib.CyclicSupport.cleanCyclic
#print axioms Peanlib.CyclicSupport.unitExt
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let clean := ``Peanlib.CyclicSupport.cleanCyclic
  for (name,n) in [(``ZMod.isCyclic_units_zero,0),(``ZMod.isCyclic_units_one,1),(``ZMod.isCyclic_units_two,2),(``ZMod.isCyclic_units_four,4)] do
    let t ← getConstInfo name
    let candidate:=mkApp (mkConst clean) (mkNatLit n)
    let .ok true := Kernel.isDefEq env {} t.type candidate | throwError "cyclic source type mismatch {name}"
    logInfo m!"concrete whole type kernel-defeq {name}"
