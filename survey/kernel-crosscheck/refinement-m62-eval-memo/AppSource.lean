import Substitution
import ExactApp
import AppGrammar
namespace RustApp
open RustConst
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def lexAux : List Nat→List Nat→List RustLevelFlags.Tok→Option (List RustLevelFlags.Tok)
  | [],pending,rev => some (RustLevelFlags.flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then lexAux cs [] (RustLevelFlags.flush pending rev)
    else if c∈[40,41,123,125,44,46,58,59,38,124,61,62,60,45,43,63,91,93,33,34,39,94,42,35,64,47] then
      lexAux cs [] ([c]::RustLevelFlags.flush pending rev)
    else none

def lex (bs : List Nat) := lexAux bs [] []
def parseApp (src grammar : List Nat) : Bool :=
  match lex (strip src false),lex grammar with
  | some x,some y => decide (x=y)
  | _,_ => false

theorem source_app : parseApp ExactApp.appRust AppGrammar.appRust=true := by rfl
theorem source_shown : parseApp ExactApp.shownRust AppGrammar.shownRust=true := by rfl
theorem source_arg : parseApp ExactApp.argRust AppGrammar.argRust=true := by rfl
theorem source_eager : parseApp ExactApp.eagerRust AppGrammar.eagerRust=true := by rfl
theorem source_ensure_pi : parseApp ExactApp.ensurePiRust AppGrammar.ensurePiRust=true := by rfl
theorem source_quick_reads : parseApp ExactApp.readQuickRust AppGrammar.readQuickRust=true := by rfl
theorem source_inst : parseApp ExactApp.instRust AppGrammar.instRust=true := by rfl
theorem source_inst_miss : parseApp ExactApp.instMissRust AppGrammar.instMissRust=true := by rfl
theorem source_open_binder : parseApp ExactApp.openBinderRust AppGrammar.openBinderRust=true := by rfl
theorem source_lambda : parseApp ExactApp.lambdaRust AppGrammar.lambdaRust=true := by rfl
theorem source_lambda_in : parseApp ExactApp.lambdaInRust AppGrammar.lambdaInRust=true := by rfl
theorem source_pi : parseApp ExactApp.piRust AppGrammar.piRust=true := by rfl
theorem source_pi_in : parseApp ExactApp.piInRust AppGrammar.piInRust=true := by rfl
theorem source_level_of : parseApp ExactApp.levelOfRust AppGrammar.levelOfRust=true := by rfl
theorem source_local_type : parseApp ExactApp.localTypeRust AppGrammar.localTypeRust=true := by rfl

#print axioms source_app
#print axioms source_shown
#print axioms source_arg
#print axioms source_eager
#print axioms source_ensure_pi
#print axioms source_quick_reads
#print axioms source_inst
#print axioms source_inst_miss
#print axioms source_open_binder
#print axioms source_lambda
#print axioms source_lambda_in
#print axioms source_pi
#print axioms source_pi_in
#print axioms source_level_of
#print axioms source_local_type
end RustApp
