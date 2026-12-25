import Audit
import Lean.Util.FoldConsts
open Lean
def exprTag : Expr → String
  | .bvar _ => "bvar"
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort _ => "sort"
  | .const .. => "const"
  | .app .. => "app"
  | .lam .. => "lam"
  | .forallE .. => "forall"
  | .letE .. => "let"
  | .lit (.natVal _) => "natLiteral"
  | .lit (.strVal _) => "stringLiteral"
  | .mdata .. => "mdata"
  | .proj .. => "proj"
def children : Expr → List Expr
  | .app a b | .lam _ a b _ | .forallE _ a b _ => [a,b]
  | .letE _ a b c _ => [a,b,c]
  | .mdata _ a | .proj _ _ a => [a]
  | _ => []
def kindTag : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
def increment (m : Std.HashMap String Nat) (s : String) := m.insert s (m.getD s 0 + 1)
partial def visit (todo : List Expr) (seen : Std.HashSet Expr) (tags : Std.HashMap String Nat) :
    Std.HashSet Expr × Std.HashMap String Nat :=
  match todo with
  | [] => (seen, tags)
  | x::rest => if seen.contains x then visit rest seen tags
              else visit (children x ++ rest) (seen.insert x) (increment tags (exprTag x))
partial def closure (env : Environment) (todo : List Name) (seen : Std.HashSet Name)
    (kinds : Std.HashMap String Nat) (exprs : Std.HashSet Expr) (tags : Std.HashMap String Nat) :
    Std.HashSet Name × Std.HashMap String Nat × Std.HashSet Expr × Std.HashMap String Nat :=
  match todo with
  | [] => (seen,kinds,exprs,tags)
  | n::rest =>
    if seen.contains n then closure env rest seen kinds exprs tags else
    match env.find? n with
    | none => closure env rest (seen.insert n) (increment kinds "MISSING") exprs tags
    | some c =>
      let es := c.type :: (c.value? true).toList
      let (exprs,tags) := visit es exprs tags
      closure env (c.getUsedConstantsAsSet.toList ++ rest) (seen.insert n) (increment kinds (kindTag c)) exprs tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := []
  for (n,c) in env.constants do
    let name := privateToUserName n
    if (Name.isPrefixOf `Peanis name || Name.isPrefixOf `Examples name) && c.isTheorem then
      roots := n :: roots
  let (_,rootTags) := visit (roots.flatMap fun n => match env.find? n with | some c => c.type :: (c.value? true).toList | none => []) {} {}
  let (names,kinds,exprs,tags) := closure env roots {} {} {} {}
  logInfo m!"roots={roots.length} rootTags={repr rootTags.toList}"
  logInfo m!"closure constants={names.size} kinds={repr kinds.toList} distinctExprs={exprs.size} tags={repr tags.toList}"
  for n in names do
    if let some (.axiomInfo _) := env.find? n then logInfo m!"AXIOM {n}"