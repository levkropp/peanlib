import SubSound
open Lean4Lean CompactDependent PermitsModel SubModel
namespace FormModel
def setAt (s n:VExpr) := app2 `Peanis.Sub.set s n
def formSubE (s f:VExpr) := app2 `Peanis.Form.sub s f
def atNE (f t:VExpr) := app2 `Peanis.Form.atN f t
def negE (f:VExpr) := app1 `Peanis.Form.neg f

def setAction : SubData→Nat→Nat
  | .single _,n=>n
  | .liftNum s,n=>setAction s n
  | .liftSet _,0=>0
  | .liftSet s,n+1=>setAction s n+1

def formSub : SubData→Form→Form
  | _,.bot=>.bot
  | s,.eq a b=>.eq (subst s a) (subst s b)
  | s,.mem a i=>.mem (subst s a) (setAction s i)
  | s,.imp a b=>.imp (formSub s a) (formSub s b)
  | s,.allN f=>.allN (formSub (.liftNum s) f)
  | s,.allS f=>.allS (formSub (.liftSet s) f)
end FormModel