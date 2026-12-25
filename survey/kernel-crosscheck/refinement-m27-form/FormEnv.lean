import FormBinding
import SubEnv
open Lean4Lean CompactDependent PermitsModel SubModel FormModel FormAuthority SleanCheckedSig
namespace FormEnv
def decls : List (Name×RConstant) :=
  (SubBinding.sigRows++FormBinding.sigRows).map fun (n,d)=>(n,⟨d.uvars,PermitsEnv.toR d.type⟩)
def base : CheckedSig := (build decls initial).getD initial
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseBuilt : (build decls initial).isSome=true := by decide
def rules := (SubAuthority.finiteRules++FormAuthority.finiteRules).map Prod.snd
def full : PermitsEnv.State base :=
  (PermitsEnv.buildRules base rules (PermitsEnv.init base)).getD (PermitsEnv.init base)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullBuilt : (PermitsEnv.buildRules base rules (PermitsEnv.init base)).isSome=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sig : Sig full.env := by
  constructor
  · constructor <;> rfl
  all_goals rfl
theorem admittedExact : full.admitted=rules := by rfl
theorem exactOld : ∀ r∈SubAuthority.finiteRules,full.env.defeqs r.2 := by
  intro r hr
  apply full.admissible
  rw [admittedExact]
  exact List.mem_map.mpr ⟨r,List.mem_append.mpr (.inl hr),rfl⟩
theorem exactNew : ∀ r∈FormAuthority.finiteRules,full.env.defeqs r.2 := by
  intro r hr
  apply full.admissible
  rw [admittedExact]
  exact List.mem_map.mpr ⟨r,List.mem_append.mpr (.inr hr),rfl⟩
theorem instOld : SubAuthority.Instances full.env 0 [] :=
  SubAuthority.instances full.ord sig.old (SubAuthority.closedRules exactOld)
theorem instNew : FormAuthority.Instances full.env 0 [] :=
  FormAuthority.instances full.ord sig (FormAuthority.closedRules exactNew)

theorem actualSub (s:SubData) (f:Form) :
    full.env.IsDefEq 0 [] (formSubE (subSem s) (formSem f)) (formSem (formSub s f)) F :=
  FormSound.formSub_sound sig instNew instOld s f
theorem actualAtN (f:Form) (t:Term) :
    full.env.IsDefEq 0 [] (atNE (formSem f) (termSem t)) (formSem (formSub (.single t) f)) F :=
  FormSound.atN_sound sig instNew instOld f t
theorem actualNeg (f:Form) :
    full.env.IsDefEq 0 [] (negE (formSem f)) (formSem (.imp f .bot)) F :=
  FormSound.neg_sound instNew f

#print axioms baseBuilt
#print axioms fullBuilt
#print axioms sig
#print axioms exactOld
#print axioms exactNew
#print axioms actualSub
#print axioms actualAtN
#print axioms actualNeg
end FormEnv