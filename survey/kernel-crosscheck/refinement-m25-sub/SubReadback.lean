import SubEnv
import PermitsReadback
open Lean4Lean CompactDependent PermitsModel SubModel
namespace SubReadback
structure SubRead (e : RExpr) where
  data : SubData
  same : erase e = subSem data

def readSub : (e:RExpr)→Option (SubRead e)
  | .app (.const n []) s =>
    if h : n=`Peanis.Sub.liftN then do
      let p ← readSub s
      return ⟨.liftNum p.data,by simp [erase,subSem,SubModel.liftN,app1,c,h,p.same]⟩
    else if h : n=`Peanis.Sub.liftS then do
      let p ← readSub s
      return ⟨.liftSet p.data,by simp [erase,subSem,SubModel.liftS,app1,c,h,p.same]⟩
    else none
  | .app (.app (.const mk []) (.app (.app (.app (.const push []) (.const ty [])) t) (.const vary [])))
      (.app (.const ident [.succ .zero]) (.const nat [])) =>
    if h : mk=`Peanis.Sub.mk ∧ push=`Peanis.push ∧ ty=`Peanis.Term ∧
        vary=`Peanis.Term.var ∧ ident=`id ∧ nat=`Nat then do
      let p ← PermitsReadback.readTerm t
      return ⟨.single p.term,by
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
        simp [erase,subSem,baseSub,pushT,idN,app1,app2,c,N,T,p.same]⟩
    else none
  | _=>none

structure NormalTerm (e : RExpr) where
  term : Term
  proof : SubEnv.full.env.IsDefEq 0 [] (erase e) (termSem term) T

def readSubTerm : (e:RExpr)→Option (NormalTerm e)
  | .app (.app (.const sub []) (.app (.const num []) s)) t =>
    if h : sub=`Peanis.Term.sub ∧ num=`Peanis.Sub.num then do
      let ps ← readSub s
      let pt ← PermitsReadback.readTerm t
      return ⟨subst ps.data pt.term,by
        obtain ⟨rfl,rfl⟩:=h
        have hp := SubEnv.actualSub ps.data pt.term
        simpa [erase,subT,numFn,app1,app2,c,ps.same,pt.same] using hp⟩
    else none
  | _=>none

def readNormal (e:RExpr) : Option (NormalTerm e) :=
  match readSubTerm e with
  | some p=>some p
  | none=>do
    let p ← PermitsReadback.readTerm e
    return ⟨p.term,by rw [p.same]; exact SubEnv.sig.termSemTy p.term⟩

/-- Compute both closed restricted term normal forms independently.
Even two distinct raw substitution expressions may compare successfully
only when exact resulting constructor terms are equal. -/
def compare (l r:RExpr) : Option (PLift (SubEnv.full.env.IsDefEq 0 [] (erase l) (erase r) T)) := do
  let a ← readNormal l
  let b ← readNormal r
  if h : a.term=b.term then
    some ⟨by
      have ha := a.proof
      rw [h] at ha
      exact .trans ha (.symm b.proof)⟩
  else none

theorem compare_sound (h:(compare l r).isSome=true) :
    SubEnv.full.env.IsDefEq 0 [] (erase l) (erase r) T := by
  cases hr : compare l r with
  | none=>simp [hr] at h
  | some q=>exact q.down

#print axioms readSub
#print axioms readSubTerm
#print axioms compare_sound
end SubReadback