import Lean.Elab.Term
import CompactPA

namespace CompactPlanTable
open Lean

def nilFor (n : Name) : Expr := mkApp (mkConst `List.nil [.zero]) (mkConst n)
def consFor (n : Name) : Expr := mkApp (mkConst `List.cons [.zero]) (mkConst n)

/-- Constructor-only shared data elaborator. No evaluation or proof
construction. All references must be prior. Kernel checks types. -/
def resolve : String → Option Expr
 | "v"=>some (mkConst `Peanis.Term.var)
 | "z"=>some (mkConst `Peanis.Term.zero)
 | "s"=>some (mkConst `Peanis.Term.succ)
 | "+"=>some (mkConst `Peanis.Term.add)
 | "*"=>some (mkConst `Peanis.Term.mul)
 | "bot"=>some (mkConst `Peanis.Form.bot)
 | "="=>some (mkConst `Peanis.Form.eq)
 | "in"=>some (mkConst `Peanis.Form.mem)
 | "imp"=>some (mkConst `Peanis.Form.imp)
 | "all"=>some (mkConst `Peanis.Form.allN)
 | "allS"=>some (mkConst `Peanis.Form.allS)
 | "refl"=>some (mkConst `Peanis.Law.refl)
 | "inj"=>some (mkConst `Peanis.Law.injective)
 | "nz"=>some (mkConst `Peanis.Law.nonzero)
 | "add0"=>some (mkConst `Peanis.Law.addZero)
 | "addS"=>some (mkConst `Peanis.Law.addSucc)
 | "mul0"=>some (mkConst `Peanis.Law.mulZero)
 | "mulS"=>some (mkConst `Peanis.Law.mulSucc)
 | "b0"=>some (mkConst `Bool.false)
 | "b1"=>some (mkConst `Bool.true)
 | "kn"=>some (nilFor `Bool)
 | "kc"=>some (consFor `Bool)
 | "cn"=>some (nilFor `Peanis.Form)
 | "cc"=>some (consFor `Peanis.Form)
 | "rn"=>some (nilFor `CompactPA.Row)
 | "rc"=>some (consFor `CompactPA.Row)
 | "hyp"=>some (mkConst `CompactPA.Hint.hyp)
 | "law"=>some (mkConst `CompactPA.Hint.law)
 | "intro"=>some (mkConst `CompactPA.Hint.intro)
 | "mp"=>some (mkConst `CompactPA.Hint.app)
 | "dne"=>some (mkConst `CompactPA.Hint.dne)
 | "gen"=>some (mkConst `CompactPA.Hint.genN)
 | "spec"=>some (mkConst `CompactPA.Hint.specN)
 | "subst"=>some (mkConst `CompactPA.Hint.subst)
 | "ind"=>some (mkConst `CompactPA.Hint.ind)
 | "row"=>some (mkConst `CompactPA.Row.mk)
 | _=>none

def readTable (table : String) : Elab.Term.TermElabM Expr := do
 let mut nodes : Array Expr := #[]
 for line in table.splitOn "\n" do
   let op::args := line.splitOn " " | throwError "missing compact constructor"
   let some head := resolve op | throwError "unsupported compact constructor {op}"
   let mut e:=head
   for arg in args do
     if arg.startsWith "n" then
       let some n := (arg.drop 1).toString.toNat? | throwError "bad natural"
       e:=mkApp e (mkRawNatLit n)
     else
       let some i := arg.toNat? | throwError "bad compact reference"
       let some a := nodes[i]? | throwError "forward compact reference"
       e:=mkApp e a
   nodes:=nodes.push e
 let some e := nodes.back? | throwError "empty compact table"
 return e
elab "compact_plan_table% " table:str : term => readTable table.getString

end CompactPlanTable
