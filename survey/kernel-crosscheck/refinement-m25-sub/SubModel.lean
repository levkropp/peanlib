import PermitsModel
import PermitsAuthority
open Lean4Lean CompactDependent PermitsModel
namespace SubModel
def S : VExpr := c `Peanis.Sub
def numFn (s : VExpr) := app1 `Peanis.Sub.num s
def numAt (s n : VExpr) := VExpr.app (numFn s) n
def subT (s t : VExpr) := app2 `Peanis.Term.sub (numFn s) t
def upT (t:VExpr) := app1 `Peanis.Term.up t
def liftN (s:VExpr) := app1 `Peanis.Sub.liftN s
def liftS (s:VExpr) := app1 `Peanis.Sub.liftS s
def pushT (t:VExpr) := VExpr.app (app2 `Peanis.push T t) (c `Peanis.Term.var)
def idN : VExpr := .app (.const `id [.succ .zero]) N
def baseSub (t : VExpr) := app2 `Peanis.Sub.mk (pushT t) idN
def fn3 (a b d body : VExpr) := fn1 a (fn2 b d body)
def v2 : VExpr := .bvar 2

inductive SubData where
  | single (replacement : Term)
  | liftNum (s : SubData)
  | liftSet (s : SubData)
  deriving DecidableEq

def subSem : SubData→VExpr
  | .single t=>baseSub (termSem t)
  | .liftNum s=>liftN (subSem s)
  | .liftSet s=>liftS (subSem s)

def up : Term→Term
  | .var n=>.var (n+1)
  | .zero=>.zero
  | .succ a=>.succ (up a)
  | .add a b=>.add (up a) (up b)
  | .mul a b=>.mul (up a) (up b)

def action : SubData→Nat→Term
  | .single t,0=>t
  | .single _,n+1=>.var n
  | .liftNum _,0=>.var 0
  | .liftNum s,n+1=>up (action s n)
  | .liftSet s,n=>action s n

def subst (s:SubData) : Term→Term
  | .var n=>action s n
  | .zero=>.zero
  | .succ a=>.succ (subst s a)
  | .add a b=>.add (subst s a) (subst s b)
  | .mul a b=>.mul (subst s a) (subst s b)

variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem inst3 (henv : env.Ordered) (A D E C : Name) (l r a b e : VExpr)
    (hD : env.HasType U (c A::G) (c D) (.sort (.succ .zero)))
    (hE : env.HasType U (c D::c A::G) (c E) (.sort (.succ .zero)))
    (hE' : env.HasType U (c D::G) (c E) (.sort (.succ .zero)))
    (h : env.IsDefEq U G (fn3 (c A) (c D) (c E) l) (fn3 (c A) (c D) (c E) r)
      (arr (c A) (arr (c D) (arr (c E) (c C)))))
    (hl : env.HasType U (c E::c D::c A::G) l (c C))
    (hr : env.HasType U (c E::c D::c A::G) r (c C))
    (ha : env.HasType U G a (c A)) (hb : env.HasType U G b (c D))
    (he : env.HasType U G e (c E)) :
    env.IsDefEq U G (((l.inst a 2).inst b 1).inst e) (((r.inst a 2).inst b 1).inst e) (c C) := by
  have hL := VEnv.HasType.lam hD (VEnv.HasType.lam hE hl)
  have hR := VEnv.HasType.lam hD (VEnv.HasType.lam hE hr)
  have h1 := inst1 (c A) (arr (c D) (arr (c E) (c C))) (fn2 (c D) (c E) l) (fn2 (c D) (c E) r) a h hL hR ha
  have hl' := VEnv.IsDefEq.instN henv ha (.succ (.succ .zero)) hl
  have hr' := VEnv.IsDefEq.instN henv ha (.succ (.succ .zero)) hr
  change env.HasType U (c E::c D::G) (l.inst a 2) (c C) at hl'
  change env.HasType U (c E::c D::G) (r.inst a 2) (c C) at hr'
  change env.IsDefEq U G (fn2 (c D) (c E) (l.inst a 2)) (fn2 (c D) (c E) (r.inst a 2))
     (arr (c D) (arr (c E) (c C))) at h1
  exact inst2 henv D E C (l.inst a 2) (r.inst a 2) b e hE' h1 hl' hr' hb he

@[simp] theorem subSem_lift (s:SubData) (n k:Nat) : (subSem s).liftN n k = subSem s := by
  induction s <;> simp [subSem,baseSub,pushT,idN,liftN,liftS,app1,app2,c,N,T,VExpr.liftN, *]
@[simp] theorem subSem_inst (s:SubData) (a:VExpr)(k:Nat) : (subSem s).inst a k = subSem s := by
  induction s <;> simp [subSem,baseSub,pushT,idN,liftN,liftS,app1,app2,c,N,T,VExpr.inst, *]

#print axioms inst3
#print axioms subSem_lift
#print axioms subSem_inst
end SubModel