import FormEnv
import SubReadback
open Lean4Lean CompactDependent PermitsModel SubModel FormModel
namespace FormReadback

structure TermNormal (e:RExpr) where
  term : Term
  proof : FormEnv.full.env.IsDefEq 0 [] (erase e) (termSem term) T

def readTermSub : (e:RExpr)→Option (TermNormal e)
  | .app (.app (.const sub []) (.app (.const num []) s)) t =>
    if h : sub=`Peanis.Term.sub ∧ num=`Peanis.Sub.num then do
      let ps ← SubReadback.readSub s
      let pt ← PermitsReadback.readTerm t
      return ⟨subst ps.data pt.term,by
        obtain ⟨rfl,rfl⟩:=h
        have hp := SubSound.sub_sound FormEnv.sig.old FormEnv.instOld ps.data pt.term
        simpa [erase,subT,numFn,app1,app2,c,ps.same,pt.same] using hp⟩
    else none
  | _=>none

def readTerm (e:RExpr) : Option (TermNormal e) :=
  match readTermSub e with
  | some p=>some p
  | none=>do
    let p ← PermitsReadback.readTerm e
    return ⟨p.term,by rw [p.same]; exact FormEnv.sig.old.termSemTy p.term⟩

structure FormNormal (e:RExpr) where
  form : Form
  proof : FormEnv.full.env.IsDefEq 0 [] (erase e) (formSem form) F

def readForm : (e:RExpr)→Option (FormNormal e)
  | .const n [] =>
    if h : n=`Peanis.Form.bot then some ⟨.bot,by simp [erase,h]; exact FormEnv.sig.formBotTy⟩ else none
  | .app (.const n []) a =>
    if h : n=`Peanis.Form.allN then do
      let p ← readForm a
      return ⟨.allN p.form,by subst n; exact .appDF FormEnv.sig.formAllNTy p.proof⟩
    else if h : n=`Peanis.Form.allS then do
      let p ← readForm a
      return ⟨.allS p.form,by subst n; exact .appDF FormEnv.sig.formAllSTy p.proof⟩
    else if h : n=`Peanis.Form.neg then do
      let p ← readForm a
      return ⟨.imp p.form .bot,by
        subst n
        exact .trans (.appDF FormEnv.sig.negTy p.proof) (FormEnv.actualNeg p.form)⟩
    else none
  | .app (.app (.const n []) a) b =>
    if h : n=`Peanis.Form.eq then do
      let p ← readTerm a
      let q ← readTerm b
      return ⟨.eq p.term q.term,by subst n; exact .appDF (.appDF FormEnv.sig.formEqTy p.proof) q.proof⟩
    else if h : n=`Peanis.Form.mem then do
      let p ← readTerm a
      match hb : b with
      | .nat i => return ⟨.mem p.term i,by subst n; rw [hb]; exact .appDF (.appDF FormEnv.sig.formMemTy p.proof) (FormEnv.sig.old.numSemTy i)⟩
      | _=>none
    else if h : n=`Peanis.Form.imp then do
      let p ← readForm a
      let q ← readForm b
      return ⟨.imp p.form q.form,by subst n; exact .appDF (.appDF FormEnv.sig.formImpTy p.proof) q.proof⟩
    else if h : n=`Peanis.Form.atN then do
      let p ← readForm a
      let q ← readTerm b
      return ⟨formSub (.single q.term) p.form,by
        subst n
        exact .trans (.appDF (.appDF FormEnv.sig.atNTy p.proof) q.proof) (FormEnv.actualAtN p.form q.term)⟩
    else if h : n=`Peanis.Form.sub then do
      let p ← SubReadback.readSub a
      let q ← readForm b
      return ⟨formSub p.data q.form,by
        subst n
        have hp : FormEnv.full.env.HasType 0 [] (erase a) S := by rw [p.same]; exact FormEnv.sig.old.subSemTy p.data
        have hp' : FormEnv.full.env.IsDefEq 0 [] (erase a) (subSem p.data) S := by rw [p.same]; exact FormEnv.sig.old.subSemTy p.data
        exact .trans (.appDF (.appDF FormEnv.sig.formSubTy hp') q.proof) (FormEnv.actualSub p.data q.form)⟩
    else none
  | _=>none

def compare (l r:RExpr) : Option (PLift (FormEnv.full.env.IsDefEq 0 [] (erase l) (erase r) F)) := do
  let a ← readForm l
  let b ← readForm r
  if h:a.form=b.form then
    some ⟨by have hp:=a.proof; rw [h] at hp; exact .trans hp (.symm b.proof)⟩
  else none

theorem compare_sound (h:(compare l r).isSome=true) :
    FormEnv.full.env.IsDefEq 0 [] (erase l) (erase r) F := by
  cases hh : compare l r with
  | none=>simp [hh] at h
  | some p=>exact p.down
#print axioms readTerm
#print axioms readForm
#print axioms compare_sound
end FormReadback