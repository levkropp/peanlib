import ActualDerives
open Lean4Lean CompactDependent DerivesCompose
namespace DerivesTests
def c (n:Name) : RExpr := .const n []
def a (f x:RExpr) := RExpr.app f x
def app1 (n:Name) (x:RExpr) := a (c n) x
def app2 (n:Name) (x y:RExpr) := a (app1 n x) y
def v (n:Nat) := app1 `Peanis.Term.var (.nat n)
def bot := c `Peanis.Form.bot
def eq (t u:RExpr) := app2 `Peanis.Form.eq t u
def atN (f t:RExpr) := app2 `Peanis.Form.atN f t
def neg (f:RExpr) := app1 `Peanis.Form.neg f
def imp (f g:RExpr) := app2 `Peanis.Form.imp f g
def nil : RExpr := a (.const `List.nil [.zero]) (c `Peanis.Form)
def cons (f fs:RExpr) : RExpr := a (a (a (.const `List.cons [.zero]) (c `Peanis.Form)) f) fs
def derive (th ctx f:RExpr) := a (app2 `Peanis.Derives th ctx) f
def pa := c `Peanis.Theory.pa
def aca := c `Peanis.Theory.aca0
def f := atN (eq (v 0) (v 1)) (v 3)
def g := eq (v 3) (v 0)
def ok (a b:RExpr) := (DerivesCompose.compare a b).isSome
example : ok (derive pa nil f) (derive pa nil g) = true := by decide
example : ok (derive pa (cons f nil) bot) (derive pa (cons g nil) bot) = true := by decide
example : ok (derive pa (cons bot nil) (neg f)) (derive pa (cons bot nil) (imp g bot)) = true := by decide
example : ok (derive pa (cons g (cons bot nil)) bot) (derive pa (cons bot (cons g nil)) bot) = false := by decide
example : ok (derive pa (cons g nil) bot) (derive pa (cons g (cons g nil)) bot) = false := by decide
example : ok (derive pa nil f) (derive aca nil g) = false := by decide
example : ok (derive pa nil f) (derive pa nil bot) = false := by decide
example : ok (derive pa (a (.const `List.nil [.succ .zero]) (c `Peanis.Form)) f) (derive pa nil g) = false := by decide
example : ok (derive pa (.nat 0) f) (derive pa nil g) = false := by decide
example : (ActualDerives.checkCase #[(1,derive pa nil f),(2,derive pa nil g)] ⟨4,1,9,0,1⟩).isSome=false := by decide
example : (ActualDerives.checkCase #[(1,derive pa nil f),(2,derive pa nil g)] ⟨4,1,2,0,2⟩).isSome=false := by decide
theorem witness : ext.env.IsDefEq 0 [] (erase (derive pa nil f)) (erase (derive pa nil g)) (.sort .zero) :=
  compare_sound (by decide)
#print axioms witness
end DerivesTests