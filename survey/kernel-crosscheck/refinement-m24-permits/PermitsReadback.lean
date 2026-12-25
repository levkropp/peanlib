import PermitsEnv
open Lean4Lean CompactDependent PermitsModel
namespace PermitsReadback

structure TermRead (e : RExpr) where
  term : Term
  same : erase e = termSem term

def readTerm : (e:RExpr)→Option (TermRead e)
  | .const n [] =>
    if h : n=`Peanis.Term.zero then some ⟨.zero,by simp [erase,termSem,c,h]⟩ else none
  | .app (.const n []) a =>
    if h : n=`Peanis.Term.var then
      match ha : a with
      | .nat i => some ⟨.var i,by simp [erase,termSem,app1,c,h,ha]⟩
      | _=>none
    else if h : n=`Peanis.Term.succ then do
      let p ← readTerm a
      return ⟨.succ p.term,by simp [erase,termSem,app1,c,h,p.same]⟩
    else none
  | .app (.app (.const n []) a) b =>
    if h : n=`Peanis.Term.add then do
      let p ← readTerm a
      let q ← readTerm b
      return ⟨.add p.term q.term,by simp [erase,termSem,app2,app1,c,h,p.same,q.same]⟩
    else if h : n=`Peanis.Term.mul then do
      let p ← readTerm a
      let q ← readTerm b
      return ⟨.mul p.term q.term,by simp [erase,termSem,app2,app1,c,h,p.same,q.same]⟩
    else none
  | _=>none

structure FormRead (e:RExpr) where
  form : Form
  same : erase e = formSem form

def readForm : (e:RExpr)→Option (FormRead e)
  | .const n [] =>
    if h : n=`Peanis.Form.bot then some ⟨.bot,by simp [erase,formSem,c,h]⟩ else none
  | .app (.const n []) a =>
    if h : n=`Peanis.Form.allN then do
      let p ← readForm a
      return ⟨.allN p.form,by simp [erase,formSem,app1,c,h,p.same]⟩
    else if h : n=`Peanis.Form.allS then do
      let p ← readForm a
      return ⟨.allS p.form,by simp [erase,formSem,app1,c,h,p.same]⟩
    else none
  | .app (.app (.const n []) a) b =>
    if h : n=`Peanis.Form.eq then do
      let p ← readTerm a
      let q ← readTerm b
      return ⟨.eq p.term q.term,by simp [erase,formSem,app2,app1,c,h,p.same,q.same]⟩
    else if h : n=`Peanis.Form.mem then do
      let p ← readTerm a
      match hb : b with
      | .nat i => return ⟨.mem p.term i,by simp [erase,formSem,app2,app1,c,h,hb,p.same]⟩
      | _ => none
    else if h : n=`Peanis.Form.imp then do
      let p ← readForm a
      let q ← readForm b
      return ⟨.imp p.form q.form,by simp [erase,formSem,app2,app1,c,h,p.same,q.same]⟩
    else none
  | _=>none

structure PermitRead (e:RExpr) where
  form : Form
  same : erase e = permits (formSem form)

def readPermit : (e:RExpr)→Option (PermitRead e)
  | .app (.app (.const n []) (.const t [])) f =>
    if h : n=`Peanis.Theory.permits ∧ t=`Peanis.Theory.pa then do
      let p ← readForm f
      return ⟨p.form,by simp [erase,permits,app2,app1,c,h.1,h.2,p.same]⟩
    else none
  | _=>none

def trueR : RExpr := .const `Bool.true []
def readTruePermit (l r:RExpr) :
    Option (PLift (PermitsEnv.full.env.IsDefEq 0 [] (erase l) (erase r) B)) :=
  if hl : l=trueR then do
    let p ← readPermit r
    if h : first p.form=true then
      some ⟨by rw [hl,p.same]; exact PermitsEnv.actualPermits p.form h⟩
    else none
  else if hr : r=trueR then do
    let p ← readPermit l
    if h : first p.form=true then
      some ⟨by rw [hr,p.same]; exact .symm (PermitsEnv.actualPermits p.form h)⟩
    else none
  else none

theorem readTruePermit_sound (h : (readTruePermit l r).isSome=true) :
    PermitsEnv.full.env.IsDefEq 0 [] (erase l) (erase r) B := by
  cases hr : readTruePermit l r with
  | none=>simp [hr] at h
  | some p=>exact p.down

#print axioms readTerm
#print axioms readForm
#print axioms readPermit
#print axioms readTruePermit_sound
end PermitsReadback