import Projection
import TargetAuthority
namespace M13TargetOnly
open PAData Peanis

/-- Candidate proof rows are in a separate zero-based namespace. Every
candidate app index is shifted by the fixed target row count; it cannot
refer into or replace the authorized target prefix. -/
def shift (offset : Nat) : DataNode → DataNode
  | .app f a => .app (offset+f) (offset+a)
  | .nat n => .nat n
  | .constant t => .constant t
  | .unsupported => .unsupported

theorem treeStep_shift (pre ts : Array (Option Tree)) (row : DataNode) :
    treeStep (pre++ts) (shift pre.size row) = treeStep ts row := by
  cases row <;> simp [shift,treeStep]
  case app f a =>
    rw [Array.getElem?_append_right (by omega),Array.getElem?_append_right (by omega)]
    simp

theorem valueStep_shift (pre vs : Array (Option Value)) (row : DataNode) :
    step (pre++vs) (shift pre.size row) = step vs row := by
  cases row <;> simp [shift,step]
  case app f a =>
    rw [Array.getElem?_append_right (by omega),Array.getElem?_append_right (by omega)]
    simp

theorem runTrees_shift (nodes : List DataNode) (pre ts : Array (Option Tree)) :
    runTrees (nodes.map (shift pre.size)) (pre++ts) = pre++runTrees nodes ts := by
  induction nodes generalizing ts with
  | nil => rfl
  | cons row rs ih =>
    change runTrees (rs.map (shift pre.size))
      ((pre++ts).push (treeStep (pre++ts) (shift pre.size row))) =
        pre++runTrees rs (ts.push (treeStep ts row))
    rw [treeStep_shift,Array.push_append,ih]

theorem runData_shift (nodes : List DataNode) (pre vs : Array (Option Value)) :
    runData (nodes.map (shift pre.size)) (pre++vs) = pre++runData nodes vs := by
  induction nodes generalizing vs with
  | nil => rfl
  | cons row rs ih =>
    change runData (rs.map (shift pre.size))
      ((pre++vs).push (step (pre++vs) (shift pre.size row))) =
        pre++runData rs (vs.push (step vs row))
    rw [valueStep_shift,Array.push_append,ih]

theorem runData_size (nodes : List DataNode) (vs : Array (Option Value)) :
    (runData nodes vs).size=vs.size+nodes.length := by
  induction nodes generalizing vs with
  | nil => simp [runData]
  | cons n ns ih =>
    change (runData ns (vs.push (step vs n))).size=vs.size+(n::ns).length
    rw [ih]; simp; omega

def combine (target cert : List DataNode) (t p : Nat) : ParsedStream :=
  ⟨target++cert.map (shift target.length),t,target.length+p⟩

theorem combined_trees (target cert : List DataNode) :
    runTrees (target++cert.map (shift target.length)) #[] =
      runTrees target #[] ++ runTrees cert #[] := by
  simp only [runTrees,List.foldl_append]
  change runTrees (cert.map (shift target.length)) (runTrees target #[]) =
    runTrees target #[] ++ runTrees cert #[]
  have h : (runTrees target #[]).size=target.length := by simp [M12Binding.runTrees_size]
  have e := runTrees_shift cert (runTrees target #[]) #[]
  simpa [h] using e

theorem combined_values (target cert : List DataNode) :
    runData (target++cert.map (shift target.length)) #[] =
      runData target #[] ++ runData cert #[] := by
  simp only [runData,List.foldl_append]
  change runData (cert.map (shift target.length)) (runData target #[]) =
    runData target #[] ++ runData cert #[]
  have h : (runData target #[]).size=target.length := by simp [runData_size]
  have e := runData_shift cert (runData target #[]) #[]
  simpa [h] using e

theorem authorized_target_unchanged (target cert : List DataNode) (t p : Nat)
    (ht : t<target.length) :
    (runData (combine target cert t p).nodes #[])[t]? = (runData target #[])[t]? := by
  simp only [combine,combined_values]
  rw [Array.getElem?_append_left (by simpa [runData_size] using ht)]

theorem untrusted_cert_root_independent (target cert : List DataNode) (t p : Nat) :
    (runData (combine target cert t p).nodes #[])[target.length+p]? =
      (runData cert #[])[p]? := by
  simp only [combine,combined_values]
  rw [Array.getElem?_append_right (by simp [runData_size])]
  simp [runData_size]

/-- Candidate cannot select its own target. The fixed exact target tree is
unchanged by appending untrusted proof rows, and successful proof selection
quotes exactly the independent certificate-only DAG root. -/
theorem target_only_accept {expected : Form} {target cert : List DataNode} {t p : Nat}
    (ht : t<target.length)
    {r : TargetAcceptance expected (combine target cert t p)}
    (ok : checkAgainst expected (combine target cert t p)=some r) :
    (runTrees target #[])[t]?.join=some (quoteForm expected) ∧
    (runTrees cert #[])[p]?.join=some (quoteProof r.selected.roots.certificate) ∧
    accept .pa expected r.selected.roots.certificate=true ∧ Derives .pa [] expected := by
  obtain ⟨a,b,h,d⟩ := target_sound ok
  simp only [combine,combined_trees] at a b
  rw [Array.getElem?_append_left (by simpa [M12Binding.runTrees_size] using ht)] at a
  rw [Array.getElem?_append_right (by simp [M12Binding.runTrees_size])] at b
  simp [M12Binding.runTrees_size] at b
  exact ⟨a,b,h,d⟩

#print axioms treeStep_shift
#print axioms runTrees_shift
#print axioms authorized_target_unchanged
#print axioms untrusted_cert_root_independent
#print axioms target_only_accept
end M13TargetOnly

