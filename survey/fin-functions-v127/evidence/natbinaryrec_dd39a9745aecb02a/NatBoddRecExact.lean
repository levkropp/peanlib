import NatBinaryRecExact
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
namespace Peanlib.NatBoddRecExact
open Peanlib.NatBinaryRecExact Peanlib.BitView Peanlib.Compare

theorem boddRecon (n:Nat):Nat.bit (cleanBodd n) (n/2)=n:=
 (codeBit (cleanBodd n) (n/2)).trans ((congrArg (fun t:Nat=>2*(n/2)+t) (codeBodd n)).trans (splitNat (Nat.succ_pos 1) n))

theorem sameTag (c:BitCert) (n:Nat):lowTag n=cleanBodd n:=
 (congrArg lowTag (boddRecon n)).symm.trans (tagBit c (cleanBodd n) (n/2))

theorem recBodd (c:BitCert) {motive:Nat→Sort u} (z:motive 0) (f:∀ b n,motive n→motive (Nat.bit b n)) {n:Nat} (h:n≠0):
 binaryRecCF z f n=congrArg motive (boddRecon n) ▸ f (cleanBodd n) (n/2) (binaryRecCF z f (n/2)) := by
 rw [recNonzero z f n h]
 change (congrArg motive (bitRecon n) ▸ f (lowTag n) (n/2) (binaryRecCF z f (n/2)))=congrArg motive (boddRecon n) ▸ _
 generalize congrArg motive (bitRecon n)=e
 revert e
 rw [sameTag c n]
 intro e;rfl
 theorem transportCF {motive : Nat → Sort u} {a b : Nat} (e:a=b) (x:motive a): (congrArg motive e ▸ x) = e ▸ x := by cases e; rfl
 theorem recBoddNative (c:BitCert) {motive:Nat→Sort u} (z:motive 0) (f:∀ b n,motive n→motive (Nat.bit b n)) {n:Nat} (h:n≠0):
 binaryRecCF z f n=boddRecon n ▸ f (cleanBodd n) (n/2) (binaryRecCF z f (n/2)) :=
 (recBodd c z f h).trans (transportCF (boddRecon n) _)
end Peanlib.NatBoddRecExact
#print axioms Peanlib.NatBoddRecExact.boddRecon
#print axioms Peanlib.NatBoddRecExact.sameTag
#print axioms Peanlib.NatBoddRecExact.recBodd
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Nat.bodd) (mkConst `Peanlib.BitView.cleanBodd) | throwError "kernel rejected clean native Nat.bodd"
 IO.println "kernel Nat.bodd definitional identity"
