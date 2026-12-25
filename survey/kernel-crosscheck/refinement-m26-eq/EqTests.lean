import ActualEq
open Lean4Lean CompactDependent EqCompose
namespace EqTests
def tr : RExpr := .const `Bool.true []
def fl : RExpr := .const `Bool.false []
def a (f x:RExpr) := RExpr.app f x
def eq (l r:RExpr) : RExpr := a (a (a (.const `Eq [.succ .zero]) (.const `Bool [])) l) r
def badEq (l r:RExpr) : RExpr := a (a (a (.const `Eq [.zero]) (.const `Bool [])) l) r
def wrongType (l r:RExpr) : RExpr := a (a (a (.const `Eq [.succ .zero]) (.const `Nat [])) l) r
def permit (th f:RExpr) : RExpr := a (a (.const `Peanis.Theory.permits []) th) f
def bot : RExpr := .const `Peanis.Form.bot []
def pa : RExpr := .const `Peanis.Theory.pa []
def aca : RExpr := .const `Peanis.Theory.aca0 []
def p := permit pa bot
def f := permit pa (a (.const `Peanis.Form.allS []) bot)
def ok (l r:RExpr) := (EqCompose.compare l r).isSome
example : ok (eq tr tr) (eq p tr) = true := by decide
example : ok (eq fl p) (eq f tr) = true := by decide
example : ok (eq tr fl) (eq fl tr) = false := by decide
example : ok (eq tr tr) (eq fl fl) = false := by decide
example : ok (eq tr tr) (badEq tr tr) = false := by decide
example : ok (eq tr tr) (wrongType tr tr) = false := by decide
example : ok (eq tr tr) (eq (permit aca bot) tr) = false := by decide
example : ok (eq tr tr) (eq f tr) = false := by decide
example : (ActualEq.checkCase #[(1,eq tr tr),(2,eq p tr)] ⟨5,1,3,0,1⟩).isSome=false := by decide
example : (ActualEq.checkCase #[(1,eq tr tr),(2,eq p tr)] ⟨5,1,2,0,2⟩).isSome=false := by decide
theorem witness : ext.IsDefEq 0 [] (erase (eq tr tr)) (erase (eq p tr)) (.sort .zero) :=
  compare_sound (by decide)
#print axioms witness
end EqTests