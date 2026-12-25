import FormReadback
import CheckedSig
open Lean4Lean CompactDependent SleanCheckedSig PermitsModel
namespace ModelExtend
structure ExtState (old : VEnv) where
  sig : CheckedSig
  env : VEnv
  same : env.constants = (eraseEnv sig.sig).constants
  ordered : env.Ordered
  oldIncl : old ≤ env

theorem incl (s : ExtState old) : eraseEnv s.sig.sig ≤ s.env := by
  constructor
  · intro n ci h
    rw [s.same]; exact h
  · intro df h; exact False.elim h

def add (s : ExtState old) (n:Name) (ci:RConstant) : Option (ExtState old) :=
  if hn : s.sig.sig n=none then
    match ht : inferR s.sig.sig ci.uvars [] ci.type with
    | some (.sort l) =>
      let vci : VConstant := ⟨ci.uvars,erase ci.type⟩
      let newsig : CheckedSig := ⟨extend s.sig.sig n ci,.const s.sig.ordered ⟨l,inferR_sound ht⟩ (extend_readback s.sig.sig n ci hn)⟩
      let newenv : VEnv := {s.env with constants := fun x => if n=x then some vci else s.env.constants x}
      have h1 : s.env.constants n=none := by rw [s.same]; simp [eraseEnv,hn]
      have hAdd : s.env.addConst n vci=some newenv := by simp [VEnv.addConst,h1,newenv]
      have hs : newenv.constants=(eraseEnv newsig.sig).constants := by
        funext x
        by_cases h : n=x <;> simp [newenv,newsig,eraseEnv,extend,h,vci]
        rw [s.same]; rfl
      have hWF : vci.WF s.env := ⟨l,(inferR_sound ht).mono (incl s)⟩
      some ⟨newsig,newenv,hs,.const s.ordered hWF hAdd,s.oldIncl.trans (VEnv.addConst_le hAdd)⟩
    | _=>none
  else none

def build (old:VEnv) : List (Name×RConstant) → ExtState old → Option (ExtState old)
  | [],s=>some s
  | (n,c)::rest,s=>do build old rest (← add s n c)

#print axioms incl
#print axioms add
end ModelExtend