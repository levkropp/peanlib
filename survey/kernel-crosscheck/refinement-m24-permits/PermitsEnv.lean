import PermitsBinding
import CheckedSig
open Lean4Lean CompactDependent PermitsModel PermitsAuthority SleanCheckedSig
namespace PermitsEnv

def toR : VExpr → RExpr
  | .bvar i=>.bvar i
  | .sort u=>.sort u
  | .const n ls=>.const n ls
  | .app a b=>.app (toR a) (toR b)
  | .lam a b=>.lam (toR a) (toR b)
  | .forallE a b=>.pi (toR a) (toR b)
@[simp] theorem erase_toR (e:VExpr) : erase (toR e)=e := by
  induction e <;> simp [erase,toR, *]

def decls : List (Name×RConstant) :=
  PermitsBinding.sigRows.map fun (n,d) => (n,⟨d.uvars,toR d.type⟩)

def base : CheckedSig := (build decls initial).getD initial
theorem baseBuilt : (build decls initial).isSome=true := by decide

structure State (s : CheckedSig) where
  env : VEnv
  incl : eraseEnv s.sig ≤ env
  ord : env.Ordered
  admitted : List VDefEq
  admissible : ∀ d ∈ admitted, env.defeqs d

def init (s : CheckedSig) : State s :=
  ⟨eraseEnv s.sig,VEnv.LE.rfl,s.ordered,[],by simp⟩

/-- Rule endpoints must be independently well typed using only stock
authenticated finite signatures. Exact additional Eq authority is admitted
separately from the external fixed rule identities, not just well typed. -/
def add (s : CheckedSig) (st : State s) (d : VDefEq) : Option (State s) :=
  if hl : inferR s.sig d.uvars [] (toR d.lhs) = some (toR d.type) then
    if hr : inferR s.sig d.uvars [] (toR d.rhs) = some (toR d.type) then
      have hL : st.env.HasType d.uvars [] d.lhs d.type := by
        simpa using (inferR_sound hl).mono st.incl
      have hR : st.env.HasType d.uvars [] d.rhs d.type := by
        simpa using (inferR_sound hr).mono st.incl
      some ⟨st.env.addDefEq d,
        st.incl.trans VEnv.addDefEq_le,
        .defeq st.ord ⟨hL,hR⟩,st.admitted++[d],by
          intro e he
          simp only [List.mem_append,List.mem_singleton] at he
          simp only [VEnv.addDefEq]
          rcases he with he|rfl
          · exact Or.inr (st.admissible e he)
          · exact Or.inl rfl⟩
    else none
  else none

def buildRules (s:CheckedSig) : List VDefEq→State s→Option (State s)
  | [],st=>some st
  | d::ds,st=>do buildRules s ds (← add s st d)

def rules := finiteRules.map Prod.snd
def full : State base := (buildRules base rules (init base)).getD (init base)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullBuilt : (buildRules base rules (init base)).isSome=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sig : Sig full.env := by constructor <;> rfl

theorem admittedExact : full.admitted=rules := by rfl
theorem exactAuthority : ∀ r∈finiteRules, full.env.defeqs r.2 := by
  intro r hr
  apply full.admissible
  rw [admittedExact]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem actualPermits (f:Form) (h:first f=true) :
    full.env.IsDefEq 0 [] (boolSem true) (permits (formSem f)) B :=
  PermitsSound.permits_true_sound full.ord sig exactAuthority f h

#print axioms baseBuilt
#print axioms fullBuilt
#print axioms sig
#print axioms exactAuthority
#print axioms actualPermits
end PermitsEnv