import OtherGrammar
import ExactDispatch
namespace RustOther
set_option maxRecDepth 4096
def dispatchTemplate : List Part := [.fixed (tokens [
  "fn","build","(","v",":","ExprView",",","env",":","&","impl","NodeEnv",")","-",">","(","ExprNode",",","Cold",")","{",
  "match","v","{","ExprView",":",":","App","(","f",",","a",")","=",">","(","Self",":",":","build_app","(","f",",","a",",","env",")",",","Cold",":",":","default","(",")",")",",",
  "_","=",">","Self",":",":","build_other","(","v",",","env",")",",","}","}"])]
theorem dispatcher_parse : parseFragment dispatchTemplate ExactDispatch.buildRust=some [] := by rfl
#print axioms dispatcher_parse
end RustOther
