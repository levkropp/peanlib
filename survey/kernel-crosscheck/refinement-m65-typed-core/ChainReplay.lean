import ChainFirst
import ChainSecond
import ChainReject
namespace RustTypedReadback
open RustByteGate CanonicalJson Lean4Lean RestrictedDependent ChainFixture SleanMetadata
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem replay_append (rows a b : List WRow) (env : VEnv) :
    replayTheorems rows env (a++b)=(replayTheorems rows env a).bind fun mid=>replayTheorems rows mid b := by
  induction a generalizing env with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,replayTheorems]
    cases h : addTheoremRow rows env r with
    | none => rfl
    | some mid => exact ih mid

def chainPrefix := chainRows.take 12
def chainMiddle := (chainRows.drop 13).take 6

theorem chain_split : chainRows=chainPrefix++(.thm 2 4 6 [] [2]::(chainMiddle++[.thm 5 4 11 [] [5]])) := by rfl
theorem prefix_replay : replayTheorems chainRows VEnv.empty chainPrefix=some VEnv.empty := by rfl
theorem middle_replay : replayTheorems chainRows firstEnv chainMiddle=some firstEnv := by rfl

theorem chain_replay : replayTheorems chainRows VEnv.empty chainRows=some secondEnv := by
  calc
    replayTheorems chainRows VEnv.empty chainRows = replayTheorems chainRows VEnv.empty (chainPrefix++(.thm 2 4 6 [] [2]::(chainMiddle++[.thm 5 4 11 [] [5]]))) :=
      congrArg (replayTheorems chainRows VEnv.empty) chain_split
    _ = some secondEnv := by
      rw [replay_append,prefix_replay]
      change ((addTheoremRow chainRows VEnv.empty (.thm 2 4 6 [] [2])).bind fun env=>replayTheorems chainRows env (chainMiddle++[.thm 5 4 11 [] [5]]))=some secondEnv
      rw [chain_first_add]
      change replayTheorems chainRows firstEnv (chainMiddle++[.thm 5 4 11 [] [5]])=some secondEnv
      rw [replay_append,middle_replay]
      change ((addTheoremRow chainRows firstEnv (.thm 5 4 11 [] [5])).bind fun env=>some env)=some secondEnv
      rw [chain_second_add]
      rfl

#print axioms replay_append
#print axioms chain_split
#print axioms prefix_replay
#print axioms middle_replay
#print axioms chain_replay
end RustTypedReadback
