import SubBinding
import PermitsEnv
open Lean4Lean CompactDependent PermitsModel SubModel SubAuthority SleanCheckedSig
namespace SubEnv
def decls : List (Name×RConstant) :=
  SubBinding.sigRows.map fun (n,d) => (n,⟨d.uvars,PermitsEnv.toR d.type⟩)
def base : CheckedSig := (build decls initial).getD initial
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseBuilt : (build decls initial).isSome=true := by decide
def rules := finiteRules.map Prod.snd
def full : PermitsEnv.State base :=
  (PermitsEnv.buildRules base rules (PermitsEnv.init base)).getD (PermitsEnv.init base)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullBuilt : (PermitsEnv.buildRules base rules (PermitsEnv.init base)).isSome=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sig : Sig full.env := by constructor <;> rfl
theorem admittedExact : full.admitted=rules := by rfl
theorem exactAuthority : ∀ r∈finiteRules,full.env.defeqs r.2 := by
  intro r hr
  apply full.admissible
  rw [admittedExact]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩
theorem actualSub (s : SubData) (t : Term) :
    full.env.IsDefEq 0 [] (subT (subSem s) (termSem t)) (termSem (subst s t)) T :=
  SubSound.termSub_sound full.ord sig exactAuthority s t
#print axioms baseBuilt
#print axioms fullBuilt
#print axioms sig
#print axioms exactAuthority
#print axioms actualSub
end SubEnv