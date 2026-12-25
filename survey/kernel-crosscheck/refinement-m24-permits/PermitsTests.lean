import ActualPermits
open Lean4Lean CompactDependent PermitsReadback ActualPermits
namespace PermitsTests
def tr : RExpr := .const `Bool.true []
def fl : RExpr := .const `Bool.false []
def bot : RExpr := .const `Peanis.Form.bot []
def allS : RExpr := .app (.const `Peanis.Form.allS []) bot
def badMem : RExpr := .app (.app (.const `Peanis.Form.mem []) (.const `Peanis.Term.zero [])) (.nat 0)
def permit (th f : RExpr) : RExpr := .app (.app (.const `Peanis.Theory.permits []) th) f
def pa : RExpr := .const `Peanis.Theory.pa []
def aca : RExpr := .const `Peanis.Theory.aca0 []
example : (readTruePermit tr (permit pa bot)).isSome=true := by decide
example : (readTruePermit (permit pa bot) tr).isSome=true := by decide
example : (readTruePermit tr (permit pa allS)).isSome=false := by decide
example : (readTruePermit tr (permit pa badMem)).isSome=false := by decide
example : (readTruePermit tr (permit aca bot)).isSome=false := by decide
example : (readTruePermit fl (permit pa bot)).isSome=false := by decide
example : (readTruePermit tr (permit pa (.nat 0))).isSome=false := by decide
example : (checkCase #[(4,tr),(99,permit pa bot)] ⟨1,4,99,0,1⟩).isSome=true := by decide
example : (checkCase #[(4,tr),(99,permit pa bot)] ⟨1,4,100,0,1⟩).isSome=false := by decide
example : (checkCase #[(4,tr),(99,permit pa bot)] ⟨1,4,99,0,2⟩).isSome=false := by decide
theorem actualWitness : PermitsEnv.full.env.IsDefEq 0 [] (erase tr) (erase (permit pa bot)) PermitsModel.B :=
  readTruePermit_sound (by decide)
#print axioms actualWitness
end PermitsTests