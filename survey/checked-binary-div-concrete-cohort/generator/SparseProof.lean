import BinaryDivSupport
import BinaryCleanLand
open Peanlib.ScopeListSum Lean Meta Elab Command
def cleanHasNotBit (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n) ≠ 1
theorem zeroNotBit : cleanHasNotBit 2 0 := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
theorem negNotBit (p:PosNum) : cleanHasNotBit 2 (ZNum.ctorIdx (.neg p)) := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
noncomputable def sparseClean (z:ZNum) : Num :=
 (ZNum.rec (motive := fun t => (cleanHasNotBit 2 (ZNum.ctorIdx t) → Num) → Num)
    (fun e => e zeroNotBit)
    (fun p _=>.pos p)
    (fun p e=>e (negNotBit p))
    z) (fun _=>.zero)
#print axioms sparseClean
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Num.ofZNum) (mkConst ``sparseClean) | throwError "not defeq"
 logInfo "sparse proof replacement kernel defeq original"
