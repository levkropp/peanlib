import Audit
open Lean
structure Features where
  dependentPi : Bool := false
  polymorphicConst : Bool := false
  nonzeroSort : Bool := false
  letExpr : Bool := false
  projection : Bool := false
  natLit : Bool := false
  stringLit : Bool := false
  hasMetadata : Bool := false
  otherConst : Bool := false
  badVars : Bool := false
  deriving Inhabited

partial def scan (todo : List Expr) (seen : Std.HashSet Expr) (f : Features) : Features :=
  match todo with
  | [] => f
  | e::rest =>
    if seen.contains e then scan rest seen f else
    let seen := seen.insert e
    match e with
    | .sort l => scan rest seen { f with nonzeroSort := f.nonzeroSort || l != .zero }
    | .const n ls => scan rest seen { f with polymorphicConst := f.polymorphicConst || !ls.isEmpty, otherConst := f.otherConst || n != `True }
    | .forallE _ a b _ =>
      scan (a::b::rest) seen {f with dependentPi := f.dependentPi || b.hasLooseBVar 0}
    | .lam _ a b _ | .app a b => scan (a::b::rest) seen f
    | .letE _ a b c _ => scan (a::b::c::rest) seen {f with letExpr := true}
    | .proj _ _ x => scan (x::rest) seen {f with projection := true}
    | .mdata _ x => scan (x::rest) seen {f with hasMetadata := true}
    | .lit (.natVal _) => scan rest seen {f with natLit := true}
    | .lit (.strVal _) => scan rest seen {f with stringLit := true}
    | .fvar _ | .mvar _ => scan rest seen {f with badVars := true}
    | .bvar _ => scan rest seen f

def features (c : ConstantInfo) := scan (c.type :: (c.value? true).toList) {} {}
def strict (f : Features) :=
  !(f.dependentPi || f.polymorphicConst || f.nonzeroSort || f.letExpr ||
    f.projection || f.natLit || f.stringLit || f.hasMetadata || f.otherConst || f.badVars)
def broad (f : Features) :=
  !(f.dependentPi || f.polymorphicConst || f.letExpr ||
    f.projection || f.natLit || f.stringLit || f.hasMetadata || f.badVars)
def withDep (f : Features) :=
  !(f.polymorphicConst || f.letExpr || f.projection || f.natLit || f.stringLit || f.hasMetadata || f.badVars)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array (Name × Features × Features) := #[]
  for (n,c) in env.constants do
    let name := privateToUserName n
    if (Name.isPrefixOf `Peanis name || Name.isPrefixOf `Examples name) && c.isTheorem then
      all := all.push (n, features c, scan [c.type] {} {})
  logInfo m!"roots={all.size}"
  let count (p : Features → Bool) := (all.filter (fun (_,f,_) => p f)).size
  logInfo m!"strict type+value syntax={count strict}; relaxed all constants/numeric sort syntax={count broad}; also permit dependent Pi={count withDep}"
  logInfo m!"root type only strict={(all.filter fun (_,_,f) => strict f).size}; broad={(all.filter fun (_,_,f) => broad f).size}"
  for (label,p) in [("dependent Pi", Features.dependentPi),("universe arguments",Features.polymorphicConst),
      ("nonzero sort",Features.nonzeroSort),("let",Features.letExpr),("projection",Features.projection),
      ("Nat literals",Features.natLit),("String literals",Features.stringLit),("metadata",Features.hasMetadata),
      ("other constant",Features.otherConst),("free/meta vars",Features.badVars)] do
    logInfo m!"{label}: {count p}"