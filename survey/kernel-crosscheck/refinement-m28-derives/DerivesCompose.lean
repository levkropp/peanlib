import ModelExtend
open Lean4Lean CompactDependent PermitsModel ModelExtend
namespace DerivesCompose
def Th : VExpr := c `Peanis.Theory
def type0 : VExpr := .sort (.succ .zero)
def L (u:VLevel) (a:VExpr) := VExpr.app (.const `List [u]) a
def listF : VExpr := L .zero F
def listTy : VExpr := .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))
def nilTy : VExpr := .forallE (.sort (.succ (.param 0))) (L (.param 0) (.bvar 0))
def consTy : VExpr := .forallE (.sort (.succ (.param 0)))
    (.forallE (.bvar 0) (.forallE (L (.param 0) (.bvar 1)) (L (.param 0) (.bvar 2))))
def derivesTy : VExpr := arr Th (arr listF (arr F (.sort .zero)))
def sigRows : List (Name×VConstant) :=
  [(`Peanis.Theory,⟨0,type0⟩),(`Peanis.Theory.pa,⟨0,Th⟩),
   (`List,⟨1,listTy⟩),(`List.nil,⟨1,nilTy⟩),(`List.cons,⟨1,consTy⟩),
   (`Peanis.Derives,⟨0,derivesTy⟩)]
def decls : List (Name×RConstant) := sigRows.map fun (n,d)=>(n,⟨d.uvars,PermitsEnv.toR d.type⟩)
def init : ExtState FormEnv.full.env :=
  ⟨FormEnv.base,FormEnv.full.env,rfl,FormEnv.full.ord,VEnv.LE.rfl⟩
def ext : ExtState FormEnv.full.env := (ModelExtend.build FormEnv.full.env decls init).getD init
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extBuilt : (ModelExtend.build FormEnv.full.env decls init).isSome=true := by decide

def nilF : VExpr := .app (.const `List.nil [.zero]) F
def consF (a b : VExpr) : VExpr := .app (.app (.app (.const `List.cons [.zero]) F) a) b
def derives (g f:VExpr) := VExpr.app (app2 `Peanis.Derives (c `Peanis.Theory.pa) g) f

def ctxSem : List Form→VExpr
  | []=>nilF
  | f::fs=>consF (formSem f) (ctxSem fs)

theorem formTy : ext.env.HasType 0 [] F type0 := FormEnv.sig.formTy.mono ext.oldIncl
theorem paTy : ext.env.HasType 0 [] (c `Peanis.Theory.pa) Th :=
  PermitsAuthority.tc _ _ (by rfl) rfl
theorem nilFTy : ext.env.HasType 0 [] nilF listF := by
  have hc : ext.env.constants `List.nil=some ⟨1,nilTy⟩ := by rfl
  have h : ext.env.HasType 0 [] (.const `List.nil [.zero]) (nilTy.instL [.zero]) :=
    .constDF hc (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  exact .appDF h formTy
theorem consHeadTy : ext.env.HasType 0 [] (.app (.const `List.cons [.zero]) F) (arr F (arr listF listF)) := by
  have hc : ext.env.constants `List.cons=some ⟨1,consTy⟩ := by rfl
  have h : ext.env.HasType 0 [] (.const `List.cons [.zero]) (consTy.instL [.zero]) :=
    .constDF hc (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  exact .appDF h formTy
theorem derivesHeadTy : ext.env.HasType 0 [] (app1 `Peanis.Derives (c `Peanis.Theory.pa)) (arr listF (arr F (.sort .zero))) := by
  have h : ext.env.HasType 0 [] (c `Peanis.Derives) derivesTy :=
    PermitsAuthority.tc _ _ (by rfl) rfl
  exact .appDF h paTy

structure CtxRead (e:RExpr) where
  fs : List Form
  proof : ext.env.IsDefEq 0 [] (erase e) (ctxSem fs) listF

def readCtx : (e:RExpr)→Option (CtxRead e)
  | .app (.const n [.zero]) (.const ty []) =>
    if h : n=`List.nil ∧ ty=`Peanis.Form then
      some ⟨[],by obtain ⟨rfl,rfl⟩:=h; exact nilFTy⟩
    else none
  | .app (.app (.app (.const n [.zero]) (.const ty [])) h) t =>
    if hh : n=`List.cons ∧ ty=`Peanis.Form then do
      let p ← FormReadback.readForm h
      let q ← readCtx t
      return ⟨p.form::q.fs,by
        obtain ⟨rfl,rfl⟩:=hh
        exact .appDF (.appDF consHeadTy (p.proof.mono ext.oldIncl)) q.proof⟩
    else none
  | _=>none

structure DerivesRead (e:RExpr) where
  ctx : List Form
  form : Form
  proof : ext.env.IsDefEq 0 [] (erase e) (derives (ctxSem ctx) (formSem form)) (.sort .zero)

def readDerives : (e:RExpr)→Option (DerivesRead e)
  | .app (.app (.app (.const n []) (.const m [])) ctx) f =>
    if h : n=`Peanis.Derives ∧ m=`Peanis.Theory.pa then do
      let p ← readCtx ctx
      let q ← FormReadback.readForm f
      return ⟨p.fs,q.form,by
        obtain ⟨rfl,rfl⟩:=h
        exact .appDF (.appDF derivesHeadTy p.proof) (q.proof.mono ext.oldIncl)⟩
    else none
  | _=>none

def compare (l r:RExpr) : Option (PLift (ext.env.IsDefEq 0 [] (erase l) (erase r) (.sort .zero))) := do
  let a ← readDerives l
  let b ← readDerives r
  if h:a.ctx=b.ctx ∧ a.form=b.form then
    some ⟨by
      obtain ⟨h1,h2⟩:=h
      have hp:=a.proof
      rw [h1,h2] at hp
      exact .trans hp (.symm b.proof)⟩
  else none

theorem compare_sound (h:(compare l r).isSome=true) :
    ext.env.IsDefEq 0 [] (erase l) (erase r) (.sort .zero) := by
  cases hh : compare l r with
  | none=>simp [hh] at h
  | some p=>exact p.down

#print axioms extBuilt
#print axioms nilFTy
#print axioms consHeadTy
#print axioms derivesHeadTy
#print axioms readCtx
#print axioms readDerives
#print axioms compare_sound
end DerivesCompose