import PermitsReadback
import CheckedSig
open Lean4Lean CompactDependent PermitsModel
namespace EqCompose

def eqType : VExpr := .forallE (.sort (.param 0))
  (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

def eqDecl : VConstant := ⟨1,eqType⟩
def ext : VEnv := (PermitsEnv.full.env.addConst `Eq eqDecl).getD PermitsEnv.full.env

theorem ext_add : PermitsEnv.full.env.addConst `Eq eqDecl=some ext := by rfl
theorem oldIncl : PermitsEnv.full.env≤ext := VEnv.addConst_le ext_add

def inferEqWF : Option (PLift (eqDecl.WF PermitsEnv.full.env)) :=
  match h : inferR PermitsEnv.base.sig 1 [] (PermitsEnv.toR eqType) with
  | some (.sort l) => some ⟨⟨l,by
      simpa [eqDecl,erase] using (inferR_sound h).mono PermitsEnv.full.incl⟩⟩
  | _=>none
theorem eqWF : eqDecl.WF PermitsEnv.full.env := by
  have h : inferEqWF.isSome=true := by decide
  cases hh : inferEqWF with
  | none=>simp [hh] at h
  | some q=>exact q.down
theorem extOrd : ext.Ordered := .const PermitsEnv.full.ord eqWF ext_add

def eqHead : VExpr := .app (.const `Eq [.succ .zero]) B
def eqBool (a b:VExpr) := VExpr.app (.app eqHead a) b

theorem eqHeadTy : ext.HasType 0 [] eqHead (arr B (arr B (.sort .zero))) := by
  have hc : ext.constants `Eq=some eqDecl := by rfl
  have he : ext.HasType 0 [] (.const `Eq [.succ .zero])
      (eqType.instL [.succ .zero]) := .constDF hc (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have hb : ext.HasType 0 [] B (.sort (.succ .zero)) := PermitsEnv.sig.boolTy.mono oldIncl
  exact .appDF he hb

/-- The two Bool arguments are each already independently proved equal
to exact canonical Bool terms; no raw untyped child-success assumption. -/
structure BoolRead (e : RExpr) where
  val : Bool
  proof : ext.IsDefEq 0 [] (erase e) (boolSem val) B

def readBool (e:RExpr) : Option (BoolRead e) :=
  if h : e=.const `Bool.true [] then
    some ⟨true,by rw [h]; exact (PermitsEnv.sig.boolSemTy true).mono oldIncl⟩
  else if h : e=.const `Bool.false [] then
    some ⟨false,by rw [h]; exact (PermitsEnv.sig.boolSemTy false).mono oldIncl⟩
  else do
    let p ← PermitsReadback.readPermit e
    return ⟨first p.form,by
      rw [p.same]
      exact (PermitsSound.permits_sound PermitsEnv.full.ord PermitsEnv.sig PermitsEnv.exactAuthority p.form).mono oldIncl⟩

structure EqRead (e : RExpr) where
  left : Bool
  right : Bool
  proof : ext.IsDefEq 0 [] (erase e) (eqBool (boolSem left) (boolSem right)) (.sort .zero)

def readEq : (e:RExpr)→Option (EqRead e)
  | .app (.app (.app (.const n [.succ .zero]) (.const b [])) p) q =>
    if h : n=`Eq ∧ b=`Bool then do
      let a ← readBool p
      let b ← readBool q
      return ⟨a.val,b.val,by
        obtain ⟨rfl,rfl⟩:=h
        exact .appDF (.appDF eqHeadTy a.proof) b.proof⟩
    else none
  | _=>none

/-- Congruence of actual Eq applications at the same type Bool; exact
canonical left and right operand values must both match. This is not
propositional equality based on truth value of the entire proposition. -/
def compare (l r:RExpr) : Option (PLift (ext.IsDefEq 0 [] (erase l) (erase r) (.sort .zero))) := do
  let a ← readEq l
  let b ← readEq r
  if h : a.left=b.left ∧ a.right=b.right then
    some ⟨by
      obtain ⟨h1,h2⟩:=h
      have hp := a.proof
      rw [h1,h2] at hp
      exact .trans hp (.symm b.proof)⟩
  else none

theorem compare_sound (h : (compare l r).isSome=true) :
    ext.IsDefEq 0 [] (erase l) (erase r) (.sort .zero) := by
  cases hh : compare l r with
  | none=>simp [hh] at h
  | some p=>exact p.down

#print axioms eqWF
#print axioms extOrd
#print axioms eqHeadTy
#print axioms readBool
#print axioms readEq
#print axioms compare_sound
end EqCompose