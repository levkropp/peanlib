import Arithmetic
import Mathlib.Data.Nat.Digits.Defs
namespace Peanlib.DecimalOffsetExact
set_option maxHeartbeats 10000000

theorem lengthOffset (b f n : Nat) (l1 l2 : List Char) (k:Nat) (h:l1.length=l2.length+k) :
    (Nat.toDigitsCore b f n l1).length=(Nat.toDigitsCore b f n l2).length+k := by
  induction f generalizing n l1 l2 with
  | zero=>exact h
  | succ f ih=>
    let d:=Nat.digitChar (n%b)
    change (if n/b=0 then d::l1 else Nat.toDigitsCore b f (n/b) (d::l1)).length =
      (if n/b=0 then d::l2 else Nat.toDigitsCore b f (n/b) (d::l2)).length+k
    have ext : (d::l1).length=(d::l2).length+k := Replay.arithmetic l1.length l2.length k h
    by_cases q:n/b=0
    · rw [if_pos q,if_pos q];exact ext
    · rw [if_neg q,if_neg q];exact ih (n/b) (d::l1) (d::l2) ext

theorem toDigitsCore_lens_eq_aux (b f:Nat) : ∀ (n:Nat) (l1 l2:List Char), l1.length=l2.length →
    (Nat.toDigitsCore b f n l1).length=(Nat.toDigitsCore b f n l2).length := by
  intro n l1 l2 h
  exact lengthOffset b f n l1 l2 0 h

theorem toDigitsCore_lens_eq (b f:Nat) : ∀ (n:Nat) (c:Char) (tl:List Char),
    (Nat.toDigitsCore b f n (c::tl)).length=(Nat.toDigitsCore b f n tl).length+1 :=
  fun n c tl=>lengthOffset b f n (c::tl) tl 1 rfl
end Peanlib.DecimalOffsetExact
#print axioms Peanlib.DecimalOffsetExact.toDigitsCore_lens_eq_aux
#print axioms Peanlib.DecimalOffsetExact.toDigitsCore_lens_eq
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (src,view,dst) in [
    (`Nat.toDigitsCore_lens_eq_aux,`Peanlib.DecimalOffsetExact.toDigitsCore_lens_eq_aux,`Peanlib.DecimalOffsetExact.raw_aux),
    (`Nat.toDigitsCore_lens_eq,`Peanlib.DecimalOffsetExact.toDigitsCore_lens_eq,`Peanlib.DecimalOffsetExact.raw_lens)] do
    let some (.thmInfo raw) := env.find? src | throwError "actual source theorem missing"
    addDecl (.thmDecl {name:=dst,levelParams:=raw.levelParams,type:=raw.type,value:=mkConst view})
#print axioms Peanlib.DecimalOffsetExact.raw_aux
#print axioms Peanlib.DecimalOffsetExact.raw_lens
