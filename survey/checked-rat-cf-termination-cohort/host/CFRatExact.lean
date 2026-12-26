import CFRatSupport
namespace Peanlib.CFRatExact
open GenContFract
open Peanlib.RatCoreBridge Peanlib.CFRatSupport
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem exactInv : ∀ {q : Rat}, rlt rzero q → Int.lt (pairOf (rinv q)).fr.num q.num :=
  Peanlib.NNRatStructural.exact_4c091710f721
theorem exactDecrease : ∀ {q : Rat} {n : Nat} {p p' : IntFractPair Rat}, cfStream q n = some p → cfStream q (n+1) = some p' → Int.lt p'.fr.num p.fr.num := by
  intro q n p p' hp hp'
  exact streamDecrease q n p p' hp hp'
theorem exactBound : ∀ {q : Rat} {n : Nat} {p : IntFractPair Rat}, cfStream q n = some p → Int.le p.fr.num (Int.sub (pairOf q).fr.num (Int.ofNat n)) := by
  intro q n p hp
  exact streamBound q n p hp
theorem exactNone : ∀ q : Rat, ∃ n : Nat, cfStream q n = none :=
  fun q => ⟨(pairOf q).fr.num.natAbs.succ,streamNone q⟩
theorem exactTerm : ∀ q : Rat, ∃ n : Nat, Option.map (fun p : IntFractPair Rat => (⟨rone,rint p.b⟩ : GenContFract.Pair Rat)) (cfStream q n.succ) = none := by
  intro q
  let n := (pairOf q).fr.num.natAbs.succ
  have hn : cfStream q n.succ=none := streamNextNone q n (streamNone q)
  exact ⟨n,congrArg (Option.map (fun p : IntFractPair Rat => (⟨rone,rint p.b⟩ : GenContFract.Pair Rat))) hn⟩
end Peanlib.CFRatExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[
    (`GenContFract.IntFractPair.of_inv_fr_num_lt_num_of_pos,`Peanlib.CFRatExact.exactInv),
    (`GenContFract.IntFractPair.stream_succ_nth_fr_num_lt_nth_fr_num_rat,`Peanlib.CFRatExact.exactDecrease),
    (`GenContFract.IntFractPair.stream_nth_fr_num_le_fr_num_sub_n_rat,`Peanlib.CFRatExact.exactBound),
    (`GenContFract.IntFractPair.exists_nth_stream_eq_none_of_rat,`Peanlib.CFRatExact.exactNone),
    (`GenContFract.terminates_of_rat,`Peanlib.CFRatExact.exactTerm)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing original {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "original exact type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof depends on axioms: {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.CFRatExact.exactInv
#print axioms Peanlib.CFRatExact.exactDecrease
#print axioms Peanlib.CFRatExact.exactBound
#print axioms Peanlib.CFRatExact.exactNone
#print axioms Peanlib.CFRatExact.exactTerm
