import ActualForm
open Lean4Lean CompactDependent FormReadback
namespace FormTests
def c (n:Name) : RExpr := .const n []
def a (f x:RExpr) := RExpr.app f x
def app1 (n:Name) (x:RExpr) := a (c n) x
def app2 (n:Name) (x y:RExpr) := a (app1 n x) y
def var (n:Nat) := app1 `Peanis.Term.var (.nat n)
def eq (t u:RExpr) := app2 `Peanis.Form.eq t u
def allN (f:RExpr) := app1 `Peanis.Form.allN f
def allS (f:RExpr) := app1 `Peanis.Form.allS f
def mem (t:RExpr)(n:Nat) := app2 `Peanis.Form.mem t (.nat n)
def atN (f t:RExpr) := app2 `Peanis.Form.atN f t
def bot := c `Peanis.Form.bot
def neg (p:RExpr) := app1 `Peanis.Form.neg p
def imp (p q:RExpr) := app2 `Peanis.Form.imp p q
def base (t:RExpr) : RExpr := app2 `Peanis.Sub.mk
  (a (app2 `Peanis.push (c `Peanis.Term) t) (c `Peanis.Term.var))
  (a (.const `id [.succ .zero]) (c `Nat))
def sub (s f:RExpr) := app2 `Peanis.Form.sub s f
def liftSet (s:RExpr) := app1 `Peanis.Sub.liftS s
def ok (a b:RExpr) := (FormReadback.compare a b).isSome
example : ok (atN (eq (var 0) (var 1)) (var 3)) (eq (var 3) (var 0)) = true := by decide
example : ok (atN (allN (eq (var 1) (var 0))) (var 3)) (allN (eq (var 4) (var 0))) = true := by decide
example : ok (sub (liftSet (base (var 3))) (mem (var 0) 1)) (mem (var 3) 1) = true := by decide
example : ok (neg bot) (imp bot bot) = true := by decide
example : ok (atN (allN (eq (var 1) (var 0))) (var 3)) (allN (eq (var 3) (var 0))) = false := by decide
example : ok (atN (eq (var 0) (var 1)) (var 3)) (eq (var 0) (var 3)) = false := by decide
example : ok (sub (liftSet (base (var 3))) (mem (var 0) 1)) (mem (var 3) 0) = false := by decide
example : ok (neg bot) bot = false := by decide
example : ok (atN (.nat 0) (var 3)) bot = false := by decide
example : ok (atN bot (.nat 0)) bot = false := by decide
example : (ActualForm.checkCase #[(4,neg bot),(9,imp bot bot)] ⟨1,4,8,0,1⟩).isSome=false := by decide
example : (ActualForm.checkCase #[(4,neg bot),(9,imp bot bot)] ⟨1,4,9,0,2⟩).isSome=false := by decide
theorem liftedWitness : FormEnv.full.env.IsDefEq 0 []
    (erase (atN (allN (eq (var 1) (var 0))) (var 3)))
    (erase (allN (eq (var 4) (var 0)))) PermitsModel.F := compare_sound (by decide)
#print axioms liftedWitness
end FormTests