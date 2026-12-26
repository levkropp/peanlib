import Replay
import Mathlib.Data.Num.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.SNumTerminalExact
set_option maxHeartbeats 64000000
abbrev P (a b:Prop):=(a→b→False)→False
abbrev G (b z u v:Nat):=P (u*v=0) (u+2*z=v+b)
abbrev Target := ∀ b z u v a c:Nat,G b z u v→G b z a c→P (u=a) (v=c)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.SNumTerminalExact.Target
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "signed terminal PA graph mismatch"
  addDecl (.thmDecl {name:=`Peanlib.SNumTerminalExact.law,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

-- Canonical signed coordinates for the four signed terminal constructors.
-- Nonterminal strings cannot arise from either full original source type.
def coords : SNum→Nat×Nat
  | .zero false => (0,0)
  | .zero true => (0,1)
  | .nz (.msb false) => (0,2)
  | .nz (.msb true) => (1,0)
  | .nz (.bit _ _) => (0,0)

inductive Terminal : SNum→Prop where
  | zero (b:Bool):Terminal (.zero b)
  | msb (b:Bool):Terminal (.nz (.msb b))

theorem terminalInj (s t:SNum) (hs:Terminal s) (ht:Terminal t) (h1:(coords s).1=(coords t).1) (h2:(coords s).2=(coords t).2):s=t := by
  cases hs with
  | zero b=>cases ht with
    | zero c=>cases b <;> cases c <;> first | rfl | contradiction
    | msb c=>cases b <;> cases c <;> first | rfl | contradiction
  | msb b=>cases ht with
    | zero c=>cases b <;> cases c <;> first | rfl | contradiction
    | msb c=>cases b <;> cases c <;> first | rfl | contradiction

theorem termBit (b z:Bool):Terminal (SNum.bit b (.zero z)) := by cases b <;> cases z <;> first | exact Terminal.zero _ | exact Terminal.msb _
theorem actualGraph (b z:Bool):G b.toNat z.toNat (coords (SNum.bit b (.zero z))).1 (coords (SNum.bit b (.zero z))).2 := by
  cases b <;> cases z <;> intro no <;> exact no rfl rfl

theorem targetZeroGraph (b:Bool):G b.toNat b.toNat (coords (.zero b)).1 (coords (.zero b)).2 := by cases b <;> intro no <;> exact no rfl rfl
theorem targetOneGraph (b:Bool):G b.toNat (decide (¬ b=true)).toNat (coords (.nz (.msb b))).1 (coords (.nz (.msb b))).2 := by cases b <;> intro no <;> exact no rfl rfl

theorem graphEq (b z:Bool) (s t:SNum) (hs:Terminal s) (ht:Terminal t) (gs:G b.toNat z.toNat (coords s).1 (coords s).2) (gt:G b.toNat z.toNat (coords t).1 (coords t).2):s=t := by
  have h:=law _ _ _ _ _ _ gs gt
  have hp:(coords s).1=(coords t).1 := by apply Decidable.byContradiction;intro no;exact h (fun e _=>no e)
  have hn:(coords s).2=(coords t).2 := by apply Decidable.byContradiction;intro no;exact h (fun _ e=>no e)
  exact terminalInj s t hs ht hp hn

theorem exactZero : ∀ b:Bool,SNum.bit b (SNum.zero b)=SNum.zero b := by
  intro b;exact graphEq b b _ _ (termBit b b) (Terminal.zero b) (actualGraph b b) (targetZeroGraph b)
theorem exactOne : ∀ b:Bool,SNum.bit b (SNum.zero (decide (¬ b=true)))=SNum.nz (NzsNum.msb b) := by
  intro b;exact graphEq b (decide (¬ b=true)) _ _ (termBit b (decide (¬ b=true))) (Terminal.msb b) (actualGraph b (decide (¬ b=true))) (targetOneGraph b)
#print axioms terminalInj
#print axioms exactZero
#print axioms exactOne
end Peanlib.SNumTerminalExact

