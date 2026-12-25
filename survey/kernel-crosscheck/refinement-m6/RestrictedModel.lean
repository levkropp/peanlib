import VerifiedFragment
namespace RealRestricted
open CoreTyping
def u32Max : Nat := 4294967295
def inferRust (G : Context) : Expr → Option Expr
  | .sort u => if u < u32Max then some (.sort (u+1)) else none
  | .fvar x => lookup x G
  | .const c => if c == 0 then some (.sort 0) else none
  | .pi a b => do
    let .sort u ← inferRust G a | none
    let .sort v ← inferRust G b | none
    some (.sort (if v=0 then 0 else max u v))
  | .lam x a body => do
    if (lookup x G).isSome then none else
      let .sort _ ← inferRust G a | none
      let b ← inferRust ((x,a)::G) body
      if mentions x b then none else some (.pi a b)
  | .app f a => do
    let .pi d b ← inferRust G f | none
    let ta ← inferRust G a
    if ta == d then some b else none

def theoremGate (expected value : Expr) : Bool :=
  inferRust [] expected == some (.sort 0) && inferRust [] value == some expected
-- Actual decoder's restricted, allocated-row view; abstract row read still
-- needs concrete serialized decoder/store/identity refinement.
inductive Row where
  | sortZero | trueConst | bvar (i : Nat) | pi (a b : Nat)
  | lam (a b : Nat) | app (f a : Nat) | invalid
def decode (read : Nat → Option Row) : Nat → Nat → Nat → Nat → Option (Expr × Nat)
  | 0, _, _, _ | _, 0, _, _ => none
  | f+1, budget+1, depth, i => do
    let row ← read i
    match row with
    | .sortZero => some (.sort 0,budget)
    | .trueConst => some (.const 0,budget)
    | .bvar j => if j < depth then some (.fvar (depth-1-j),budget) else none
    | .pi a b =>
      let (a,remaining) ← decode read f budget depth a
      if depth < u32Max then
        let (b,remaining) ← decode read f remaining (depth+1) b
        if mentions depth b then none else some (.pi a b,remaining)
      else none
    | .lam a b =>
      let (a,remaining) ← decode read f budget depth a
      if depth < u32Max then
        let (b,remaining) ← decode read f remaining (depth+1) b
        some (.lam depth a b,remaining)
      else none
    | .app a b =>
      let (a,remaining) ← decode read f budget depth a
      let (b,remaining) ← decode read f remaining depth b
      some (.app a b,remaining)
    | .invalid => none

-- Final data-path after authenticated byte/signature/target gate.
def run (read : Nat → Option Row) (baseline expected proof : Nat) : Bool :=
  match decode read 128 100000 0 baseline with
  | some (.sort 0, remaining) =>
    match decode read 128 remaining 0 expected with
    | some (ty,remaining) =>
      match decode read 128 remaining 0 proof with
      | some (val,_) => theoremGate ty val
      | none => false
    | none => false
  | _ => false
end RealRestricted
