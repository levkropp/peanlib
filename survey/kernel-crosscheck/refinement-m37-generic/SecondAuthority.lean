import Replay
import Lean
open Lean Peanis
namespace SecondAuthority

/-- Exact independent task-only formula, normalized original JSON
signed_cancel_offset, without proof or receipt certificate import. -/
def formula : Form := .allN (.allN (.allN
  (.eq (.add (.add (.var 2) (.var 0)) (.var 1))
       (.add (.add (.var 1) (.var 0)) (.var 2)))))
def statement : Prop := Derives .pa [] formula
def c (n:Name) (ls:List Level:=[]) := Expr.const n ls
def app (n:Name) (args:Array Expr) (ls:List Level:=[]) := mkAppN (c n ls) args
def term : Peanis.Term→Expr
 | .var n=>app `Peanis.Term.var #[.lit (.natVal n)]
 | .zero=>c `Peanis.Term.zero
 | .succ x=>app `Peanis.Term.succ #[term x]
 | .add x y=>app `Peanis.Term.add #[term x,term y]
 | .mul x y=>app `Peanis.Term.mul #[term x,term y]
def form : Form→Expr
 | .bot=>c `Peanis.Form.bot
 | .eq x y=>app `Peanis.Form.eq #[term x,term y]
 | .mem x y=>app `Peanis.Form.mem #[term x,.lit (.natVal y)]
 | .imp x y=>app `Peanis.Form.imp #[form x,form y]
 | .allN x=>app `Peanis.Form.allN #[form x]
 | .allS x=>app `Peanis.Form.allS #[form x]
def expectedType : Expr := app `Peanis.Derives #[c `Peanis.Theory.pa,app `List.nil #[c `Peanis.Form] [.zero],form formula]
run_cmd do
 let env←getEnv
 unless (env.find? `SecondReceipt.directProof).isNone do throwError "forbidden preexisting target proof"
 let .ok (.sort .zero):=Kernel.check env {} expectedType | throwError "expected closed PA proposition"
 let .ok true:=Kernel.isDefEq env {} expectedType (c `SecondAuthority.statement) | throwError "target expression mismatch"
 logInfo "exact independent authorized source statement; target proof absent"
#print axioms formula
#print axioms statement
end SecondAuthority