import Mathlib.Data.Nat.ChineseRemainder
import Lean.Util.CollectAxioms
namespace Peanlib.CRTPilot
def crVal (n m a b:Nat) : Nat :=
  if n=0 then a else if m=0 then b else
  let (c,d) := Nat.xgcd n m
  Int.toNat (Int.emod (Int.ediv (Int.add (Int.mul (Int.mul (Int.ofNat n) c) (Int.ofNat b)) (Int.mul (Int.mul (Int.ofNat m) d) (Int.ofNat a))) (Int.ofNat (Nat.gcd n m))) (Int.ofNat (Nat.lcm n m)))
def rawProjection (n m a b:Nat) (h : a%Nat.gcd n m=b%Nat.gcd n m) : Nat := (Nat.chineseRemainder' (m:=m) (n:=n) h).val
def candidateProjection (n m a b:Nat) (_h : a%Nat.gcd n m=b%Nat.gcd n m) : Nat := crVal n m a b
end Peanlib.CRTPilot
#print axioms Peanlib.CRTPilot.crVal
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let .ok ok := Kernel.isDefEq env {} (mkConst `Peanlib.CRTPilot.rawProjection) (mkConst `Peanlib.CRTPilot.candidateProjection) | throwError "kernel error"
  IO.println ok
