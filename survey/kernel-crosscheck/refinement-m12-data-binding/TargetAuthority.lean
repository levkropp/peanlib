import BoundStream
namespace PAData
open Peanis

/-- The expected target is externally authorized, e.g. a fixed source bridge.
Candidate target/certificate data are otherwise untrusted. A successful
result proves exactly expected, never a candidate-selected sentence. -/
structure TargetAcceptance (expected : Form) (parsed : ParsedStream) where
  selected : BoundSelection parsed
  sameTarget : selected.roots.target = expected
  accepted : accept .pa expected selected.roots.certificate = true
  proof : Derives .pa [] expected

def checkAgainst (expected : Form) (parsed : ParsedStream) :
    Option (TargetAcceptance expected parsed) := do
  let s ← selectBound parsed
  if he : s.roots.target = expected then
    if h : accept .pa expected s.roots.certificate then
      return ⟨s,he,h,(accept_iff.mp ⟨s.roots.certificate,h⟩).2.2⟩
    else none
  else none

theorem target_sound {expected : Form} {parsed : ParsedStream}
    {r : TargetAcceptance expected parsed} (_ : checkAgainst expected parsed = some r) :
    (runTrees parsed.nodes #[])[parsed.targetId]?.join = some (quoteForm expected) ∧
    (runTrees parsed.nodes #[])[parsed.certId]?.join = some (quoteProof r.selected.roots.certificate) ∧
    accept .pa expected r.selected.roots.certificate = true ∧
    Derives .pa [] expected := by
  have h := roots_sound r.selected.selected
  exact ⟨r.sameTarget ▸ h.1,h.2,r.accepted,r.proof⟩

theorem reject_wrong_target {expected : Form} {parsed : ParsedStream}
    {s : BoundSelection parsed} (hs : selectBound parsed = some s)
    (h : s.roots.target ≠ expected) :
    checkAgainst expected parsed = none := by
  simp [checkAgainst,hs,h]

#print axioms checkAgainst
#print axioms target_sound
#print axioms reject_wrong_target
end PAData