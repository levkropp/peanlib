import TraceChecker
import ClosedAuthority
open Lean4Lean CompactDependent
namespace PermitsModel

def N : VExpr := .const `Nat []
def T : VExpr := .const `Peanis.Term []
def F : VExpr := .const `Peanis.Form []
def B : VExpr := .const `Bool []
def Th : VExpr := .const `Peanis.Theory []
def c (n : Name) : VExpr := .const n []
def app1 (n:Name) (a:VExpr) := VExpr.app (c n) a
def app2 (n:Name) (a b:VExpr) := VExpr.app (app1 n a) b
def arr (a b:VExpr) := VExpr.forallE a b
def fn1 (a b:VExpr) := VExpr.lam a b
def fn2 (a b e:VExpr) := fn1 a (fn1 b e)
def v0 : VExpr := .bvar 0
def v1 : VExpr := .bvar 1
def fo (f:VExpr) := app1 `Peanis.Form.firstOrder f
def permits (f:VExpr) := app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) f
def andB (a b:VExpr) := app2 `Bool.and a b
def boolSem : Bool→VExpr
  | true=>c `Bool.true
  | false=>c `Bool.false

inductive Term where
  | var (n:Nat) | zero | succ (a:Term) | add (a b:Term) | mul (a b:Term)
  deriving DecidableEq
inductive Form where
  | bot | eq (a b:Term) | mem (a:Term) (i:Nat)
  | imp (a b:Form) | allN (a:Form) | allS (a:Form)
  deriving DecidableEq

def termSem : Term→VExpr
  | .zero=>c `Peanis.Term.zero
  | .var n=>app1 `Peanis.Term.var (natSem n)
  | .succ a=>app1 `Peanis.Term.succ (termSem a)
  | .add a b=>app2 `Peanis.Term.add (termSem a) (termSem b)
  | .mul a b=>app2 `Peanis.Term.mul (termSem a) (termSem b)

def formSem : Form→VExpr
  | .bot=>c `Peanis.Form.bot
  | .eq a b=>app2 `Peanis.Form.eq (termSem a) (termSem b)
  | .mem a i=>app2 `Peanis.Form.mem (termSem a) (natSem i)
  | .imp a b=>app2 `Peanis.Form.imp (formSem a) (formSem b)
  | .allN a=>app1 `Peanis.Form.allN (formSem a)
  | .allS a=>app1 `Peanis.Form.allS (formSem a)

def first : Form→Bool
  | .bot | .eq ..=>true
  | .mem .. | .allS _=>false
  | .imp a b=>first a && first b
  | .allN a=>first a

/- Generic specialization of exact closed nondependent constant
domain equations. All formula/term/Bool/Nat rules below are such
closed, monomorphic lambda equations. -/
variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem inst1 (A C l r a : VExpr)
    (h : env.IsDefEq U G (.lam A l) (.lam A r) (.forallE A C))
    (hl : env.HasType U (A::G) l C) (hr : env.HasType U (A::G) r C)
    (ha : env.HasType U G a A) :
    env.IsDefEq U G (l.inst a) (r.inst a) (C.inst a) :=
  .trans (.symm (.beta hl ha)) (.trans (.appDF h ha) (.beta hr ha))

theorem inst2 (henv : env.Ordered) (A D C : Name) (l r a b : VExpr)
    (hD : env.HasType U (c A::G) (c D) (.sort (.succ .zero)))
    (h : env.IsDefEq U G (fn2 (c A) (c D) l) (fn2 (c A) (c D) r)
      (arr (c A) (arr (c D) (c C))))
    (hl : env.HasType U (c D::c A::G) l (c C))
    (hr : env.HasType U (c D::c A::G) r (c C))
    (ha : env.HasType U G a (c A)) (hb : env.HasType U G b (c D)) :
    env.IsDefEq U G ((l.inst a 1).inst b) ((r.inst a 1).inst b) (c C) := by
  have hL := VEnv.HasType.lam hD hl
  have hR := VEnv.HasType.lam hD hr
  have h1 := inst1 (c A) (arr (c D) (c C)) (.lam (c D) l) (.lam (c D) r) a h hL hR ha
  have hl' := VEnv.IsDefEq.instN henv ha (.succ .zero) hl
  have hr' := VEnv.IsDefEq.instN henv ha (.succ .zero) hr
  change env.HasType U (c D::G) (l.inst a 1) (c C) at hl'
  change env.HasType U (c D::G) (r.inst a 1) (c C) at hr'
  change env.IsDefEq U G (.lam (c D) (l.inst a 1)) (.lam (c D) (r.inst a 1))
      (arr (c D) (c C)) at h1
  exact inst1 (c D) (c C) (l.inst a 1) (r.inst a 1) b h1 hl' hr' hb

#print axioms inst1
#print axioms inst2
end PermitsModel