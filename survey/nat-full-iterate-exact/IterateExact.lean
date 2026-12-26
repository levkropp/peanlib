import GraphHost
import IterCell
import Replay
import Mathlib.Data.Nat.SuccPred
import Lean.Elab.Command
namespace Peanlib.IterateExact
open Peanlib.Compare Peanlib.IterCell
set_option maxHeartbeats 64000000
set_option maxRecDepth 8192
abbrev Sub (a n z:Nat) := NPair (NLe n a → n+z=a) (NLe a n → z=0)
abbrev SuccR (x y:Nat) := y=x.succ
abbrev PredR (x y:Nat) := Sub x 1 y
abbrev Rule (R:Nat→Nat→Prop) (c d n:Nat) := ∀ i x y:Nat, NLt i n → Cell c d i x → R x y → Cell c d i.succ y
abbrev Trace (R:Nat→Nat→Prop) (a n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 a) (NPair (Rule R c d n) (Cell c d n z))
abbrev SuccCorrect := ∀ a n z:Nat, Trace SuccR a n z → z=a+n
abbrev SuccTotal := ∀ a n:Nat,NEx fun z=>Trace SuccR a n z
abbrev PredCorrect := ∀ a n z:Nat, Trace PredR a n z → Sub a n z
abbrev PredTotal := ∀ a n:Nat,NEx fun z=>Trace PredR a n z
abbrev Bundle := NPair SuccCorrect (NPair SuccTotal (NPair PredCorrect PredTotal))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.IterateExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA full trace type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.IterateExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem iterateStep {α:Type} (f:α→α) (n:Nat) (a:α) : Nat.iterate f n.succ a = f (Nat.iterate f n a) := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>exact ih (f a)
theorem nativeMatch {R:Nat→Nat→Prop} (f:Nat→Nat) (next:∀ x,R x (f x)) {a n z c d:Nat}
    (start:Cell c d 0 a) (step:Rule R c d n) (finish:Cell c d n z) : Nat.iterate f n a=z := by
  have row : ∀ i:Nat,i≤n→Cell c d i (Nat.iterate f i a) := by
    intro i; induction i with
    | zero=>intro _; exact start
    | succ i ih=>
      intro h; have lo:i<n:=h
      have e:=step i _ _ ((nLtIff _ _).mpr lo) (ih (Nat.le_of_lt lo)) (next _)
      exact (iterateStep f i a).symm ▸ e
  exact cellUnique (row n (Nat.le_refl _)) finish
theorem predRel (x:Nat) : PredR x x.pred := by
  apply (nsubIff _ _ _).mpr
  cases x <;> rfl
theorem succIterate : ∀ a n:Nat, Nat.iterate Nat.succ n a=a+n := by
  intro a n; apply Decidable.byContradiction; intro deny
  apply laws; intro correct rest; apply rest; intro total _
  apply total a n; intro z graph
  have e:=correct a n z graph
  apply graph; intro c ds; apply ds; intro d data; apply data; intro start rest; apply rest; intro rule finish
  exact deny ((nativeMatch (R:=SuccR) Nat.succ (fun _=>rfl) start rule finish).trans e)
theorem predIterate : ∀ a n:Nat, Nat.iterate Nat.pred n a=a-n := by
  intro a n; apply Decidable.byContradiction; intro deny
  apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro correct total
  apply total a n; intro z graph
  have e:=(nsubIff _ _ _).mp (correct a n z graph)
  apply graph; intro c ds; apply ds; intro d data; apply data; intro start rest; apply rest; intro rule finish
  exact deny ((nativeMatch Nat.pred predRel start rule finish).trans e)
end Peanlib.IterateExact
#print axioms Peanlib.IterateExact.succIterate
#print axioms Peanlib.IterateExact.predIterate

