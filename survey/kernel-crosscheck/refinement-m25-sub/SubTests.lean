import ActualSub
open Lean4Lean CompactDependent SubReadback
namespace SubTests
def c (n:Name) : RExpr := .const n []
def a (f x:RExpr) := RExpr.app f x
def app1 (n:Name) (x:RExpr) := a (c n) x
def app2 (n:Name) (x y:RExpr) := a (app1 n x) y
def var (n:Nat) := app1 `Peanis.Term.var (.nat n)
def replacement := var 7
def base : RExpr := app2 `Peanis.Sub.mk
  (a (app2 `Peanis.push (c `Peanis.Term) replacement) (c `Peanis.Term.var))
  (a (.const `id [.succ .zero]) (c `Nat))
def liftN (s:RExpr) := app1 `Peanis.Sub.liftN s
def liftS (s:RExpr) := app1 `Peanis.Sub.liftS s
def sub (s t:RExpr) := app2 `Peanis.Term.sub (app1 `Peanis.Sub.num s) t
def badBase : RExpr := app2 `Peanis.Sub.mk
  (a (app2 `Peanis.push (c `Peanis.Term) replacement) (c `Peanis.Term.var))
  (a (.const `id [.zero]) (c `Nat))
def ok (a b:RExpr) : Bool := (compare a b).isSome
example : ok (sub base (var 0)) (var 7) = true := by decide
example : ok (sub (liftN base) (var 0)) (var 0) = true := by decide
example : ok (sub (liftN base) (var 1)) (var 8) = true := by decide
example : ok (sub (liftS base) (var 0)) (var 7) = true := by decide
example : ok (sub base (var 0)) (sub (liftN base) (var 1)) = false := by decide
example : ok (sub (liftN base) (var 0)) (var 7) = false := by decide
example : ok (sub (liftN base) (var 1)) (var 7) = false := by decide
example : ok (sub badBase (var 0)) (var 7) = false := by decide
example : ok (sub base (.nat 0)) (var 7) = false := by decide
example : ok (sub base (var 0)) (.const `Bool.true []) = false := by decide
example : (ActualSub.checkCase #[(4,sub base (var 0)),(9,var 7)] ⟨1,4,8,0,1⟩).isSome=false := by decide
example : (ActualSub.checkCase #[(4,sub base (var 0)),(9,var 7)] ⟨1,4,9,0,2⟩).isSome=false := by decide
theorem witness : SubEnv.full.env.IsDefEq 0 [] (erase (sub (liftN base) (var 1))) (erase (var 8)) PermitsModel.T :=
  compare_sound (by decide)
#print axioms witness
end SubTests