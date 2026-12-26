import Lean
import BuildRust
import ExactOther
namespace RustOther
open SleanMetadata RustBuild RustWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- Lexical tokens are exact ASCII identifier byte words or individual
punctuation words. The source grammar is restricted to these branch templates
and the parsed metadata expressions in their holes. -/
abbrev Tok := List Nat

def flush (pending : List Nat) (rev : List Tok) : List Tok :=
  if pending.isEmpty then rev else pending.reverse::rev

def lexAux : List Nat→List Nat→List Tok→Option (List Tok)
  | [],pending,rev => some (flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then lexAux cs [] (flush pending rev)
    else if c∈[40,41,123,125,44,46,58,59,38,124,61,62,60,45,33] then lexAux cs [] ([c]::flush pending rev)
    else none

def lex (src : List Nat) : Option (List Tok) := lexAux src [] []

/-- Constants are short ASCII tokens. Large actual source bytes enter above,
without String decoding. -/
def tok (s : String) : Tok := s.toList.map Char.toNat
def expect (s : List Tok) (ts : List Tok) : Option (List Tok) :=
  if ts.take s.length=s then some (ts.drop s.length) else none

inductive Var where | index | rawFVar | levelFlags | nondep | own | flags | lbr | sup | flagInput | flagAccum
deriving DecidableEq, Repr
inductive Kid where | a | b | c
deriving DecidableEq, Repr
inductive MExpr where
  | num (n : Nat)
  | bool (b : Bool)
  | ref (v : Var)
  | satAdd1 (a : MExpr)
  | shl (a b : MExpr)
  | band (a b : MExpr)
  | bor (a b : MExpr)
  | eq (a b : MExpr)
  | ne (a b : MExpr)
  | lt (a b : MExpr)
  | ite (c a b : MExpr)
  | flags (c : Kid)
  | range (c : Kid)
  | parent (c : Kid)
  | wider (a b : Kid)
  | under (a : MExpr)
  | max (a b : MExpr)
  | levelConvert (a : MExpr)
deriving DecidableEq, Repr

def kid (t : Tok) : Option Kid :=
  if t=tok "nt" || t=tok "ne" then some .a
  else if t=tok "nv" then some .b
  else if t=tok "nb" then some .c else none

def plain (t : Tok) : Option MExpr :=
  if t=tok "i" then some (.ref .index)
  else if t=tok "f" then some (.ref .flagInput)
  else if t=tok "r" then some (.ref .flagAccum)
  else if t=tok "own" then some (.ref .own)
  else if t=tok "flags" then some (.ref .flags)
  else if t=tok "lbr" then some (.ref .lbr)
  else if t=tok "sup" then some (.ref .sup)
  else if t=tok "nondep" then some (.ref .nondep)
  else if t=tok "true" then some (.bool true)
  else if t=tok "false" then some (.bool false)
  else if t=tok "0" then some (.num 0)
  else if t=tok "1" then some (.num 1)
  else if t=tok "SUPPORT_MAX_RANGE" then some (.num supportMax)
  else if t=tok "SUPPORT_NONE" then some (.num supportNone)
  else if t=tok "HAS_FVAR" then some (.num 1)
  else if t=tok "HAS_EXPR_MVAR" then some (.num 2)
  else if t=tok "HAS_OWN_FVAR" then some (.num 32)
  else if t=tok "LEVEL_HAS_PARAM" then some (.num 1)
  else if t=tok "LEVEL_HAS_MVAR" then some (.num 2)
  else if t=tok "HAS_LEVEL_PARAM" then some (.num 8)
  else if t=tok "HAS_LEVEL_MVAR" then some (.num 4)
  else none

def tokens (xs : List String) : List Tok := xs.map tok

/-- Exact atomic forms from the selected source grammar. Special calls must
have their exact argument tokens; generic metadata operators are parsed below. -/
def parseSpecial (ts : List Tok) : Option (MExpr×List Tok) := do
  if let some tail := expect (tokens ["i",".","saturating_add","(","1",")"]) ts then
    some (.satAdd1 (.ref .index),tail)
  else if let some tail := expect (tokens ["1","<","<","i"]) ts then
    some (.shl (.num 1) (.ref .index),tail)
  else if let some tail := expect (tokens ["f",".","0"]) ts then
    some (.ref .rawFVar,tail)
  else if let some tail := expect (tokens ["crate",":",":","FOREIGN_FVAR"]) ts then
    some (.num halfWord,tail)
  else if let some tail := expect (tokens ["env",".","level_info","(","l",")",".","1"]) ts then
    some (.ref .levelFlags,tail)
  else if let some tail := expect (tokens ["env",".","levels_info","(","ls",")",".","1"]) ts then
    some (.ref .levelFlags,tail)
  else
    match ts with
    | c::rest =>
      match kid c with
      | some k =>
        if let some rest := expect (tokens [".","flags","(",")"]) rest then some (.flags k,rest)
        else if let some rest := expect (tokens [".","loose_bvar_range","(",")"]) rest then some (.range k,rest)
        else if let some rest := expect (tokens [".","support_for_parent","(",")"]) rest then some (.parent k,rest)
        else if let some (d::tail) := expect (tokens [".","wider","("]) rest then do
          let d ← kid d
          let tail ← expect (tokens [")"]) tail
          some (.wider k d,tail)
        else none
      | none => do pure ((← plain c),rest)
    | [] => none

mutual
def parsePrimary : Nat→List Tok→Option (MExpr×List Tok)
  | 0,_ => none
  | n+1,ts =>
    if let some rest := expect (tokens ["if"]) ts then do
      let (c,rest) ← parseExpr n rest
      let rest ← expect (tokens ["{"]) rest
      let (a,rest) ← parseExpr n rest
      let rest ← expect (tokens ["}","else","{"]) rest
      let (b,rest) ← parseExpr n rest
      let rest ← expect (tokens ["}"]) rest
      some (.ite c a b,rest)
    else if let some rest := expect (tokens ["lbr_under","("]) ts then do
      let (a,rest) ← parseExpr n rest
      let rest ← expect (tokens [")"]) rest
      some (.under a,rest)
    else if let some rest := expect (tokens ["level_flags_to_expr","("]) ts then do
      let (a,rest) ← parseExpr n rest
      let rest ← expect (tokens [")"]) rest
      some (.levelConvert a,rest)
    else parseSpecial ts
def parsePost : Nat→List Tok→Option (MExpr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parsePrimary n ts
    if let some rest := expect (tokens [".","max","("]) ts then do
      let (b,rest) ← parseExpr n rest
      let rest ← expect (tokens [")"]) rest
      some (.max a b,rest)
    else some (a,ts)
def parseAnd : Nat→List Tok→Option (MExpr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parsePost n ts
    if let some rest := expect (tokens ["&"]) ts then do
      let (b,rest) ← parsePost n rest
      some (.band a b,rest)
    else some (a,ts)
def orTail : Nat→MExpr→List Tok→Option (MExpr×List Tok)
  | 0,_,_ => none
  | n+1,a,ts =>
    if let some rest := expect (tokens ["|"]) ts then do
      let (b,rest) ← parseAnd n rest
      orTail n (.bor a b) rest
    else some (a,ts)
def parseOr : Nat→List Tok→Option (MExpr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parseAnd n ts
    orTail n a ts
def parseExpr : Nat→List Tok→Option (MExpr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parseOr n ts
    if let some rest := expect (tokens ["=","="]) ts then do
      let (b,rest) ← parseOr n rest
      some (.eq a b,rest)
    else if let some rest := expect (tokens ["!","="]) ts then do
      let (b,rest) ← parseOr n rest
      some (.ne a b,rest)
    else if let some rest := expect (tokens ["<"]) ts then do
      let (b,rest) ← parseOr n rest
      some (.lt a b,rest)
    else some (a,ts)
end

inductive Part where | fixed (ts : List Tok) | expr

def parseTemplate : List Part→List Tok→Option (List MExpr)
  | [],ts => if ts=[] then some [] else none
  | .fixed fs::rest,ts => do parseTemplate rest (← expect fs ts)
  | .expr::rest,ts => do
    let (e,ts) ← parseExpr (ts.length+10) ts
    pure (e::(← parseTemplate rest ts))

def parseFragment (template : List Part) (bytes : List Nat) : Option (List MExpr) := do
  parseTemplate template (← lex bytes)
def prefixTemplate : List Part := [.fixed (tokens ["fn", "build_other", "(", "v", ":", "ExprView", ",", "env", ":", "&", "impl", "NodeEnv", ")", "-", ">", "(", "ExprNode", ",", "Cold", ")", "{", "let", "none", "=", "Cold", ":", ":", "default", "(", ")", ";", "match", "v", "{"])]
def bvarTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "BVar", "(", "i", ")", "=", ">", "{", "let", "lbr", "="]), .expr, .fixed (tokens [";", "let", "sup", "="]), .expr, .fixed (tokens [";", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "BVar", ","]), .expr, .fixed (tokens [",", "i", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ")", "}"])]
def fvarTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "FVar", "(", "f", ")", "=", ">", "{", "let", "own", "="]), .expr, .fixed (tokens [";", "let", "flags", "="]), .expr, .fixed (tokens [";", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "FVar", ","]), .expr, .fixed (tokens [",", "f", ".", "0", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ")", "}"])]
def mvarTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "MVar", "(", "m", ")", "=", ">", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "MVar", ","]), .expr, .fixed (tokens [",", "m", ".", "0", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ",", ")", ","])]
def sortTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Sort", "(", "l", ")", "=", ">", "{", "let", "flags", "="]), .expr, .fixed (tokens [";", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "Sort", ","]), .expr, .fixed (tokens [",", "l", ".", "0", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ")", "}"])]
def constTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Const", "(", "c", ",", "ls", ")", "=", ">", "{", "let", "flags", "="]), .expr, .fixed (tokens [";", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "Const", ","]), .expr, .fixed (tokens [",", "c", ".", "0", ",", "ls", ".", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ",", ")", "}"])]
def appTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "App", "(", "f", ",", "a", ")", "=", ">", "(", "Self", ":", ":", "build_app", "(", "f", ",", "a", ",", "env", ")", ",", "none", ")", ","])]
def lamTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Lam", "(", "x", ",", "t", ",", "b", ",", "bi", ")", "=", ">", "(", "Self", ":", ":", "build_binder", "(", "ExprKind", ":", ":", "Lam", ",", "t", ",", "b", ",", "env", ")", ",", "Cold", ":", ":", "binder", "(", "x", ",", "bi", ")", ",", ")", ","])]
def piTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Pi", "(", "x", ",", "t", ",", "b", ",", "bi", ")", "=", ">", "(", "Self", ":", ":", "build_binder", "(", "ExprKind", ":", ":", "Pi", ",", "t", ",", "b", ",", "env", ")", ",", "Cold", ":", ":", "binder", "(", "x", ",", "bi", ")", ",", ")", ","])]
def letTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Let", "(", "x", ",", "t", ",", "val", ",", "b", ",", "nondep", ")", "=", ">", "{", "let", "(", "nt", ",", "nv", ",", "nb", ")", "=", "(", "&", "env", ".", "e", "(", "t", ")", ",", "&", "env", ".", "e", "(", "val", ")", ",", "&", "env", ".", "e", "(", "b", ")", ")", ";", "let", "flags", "="]), .expr, .fixed (tokens [";", "let", "lbr", "="]), .expr, .fixed (tokens [";", "let", "n", "=", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "Let", ","]), .expr, .fixed (tokens [",", "t", ".", "0", ",", "val", ".", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ";", "(", "n", ",", "Cold", ":", ":", "let_", "(", "x", ",", "b", ")", ")", "}"])]
def natSmallTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Nat", "(", "crate", ":", ":", "NatValue", ":", ":", "Small", "(", "v", ")", ")", "=", ">", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "NatLit", ","]), .expr, .fixed (tokens [",", "v", "as", "u32", ",", "(", "v", ">", ">", "32", ")", "as", "u32", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ",", ")", ","])]
def natBigTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Nat", "(", "crate", ":", ":", "NatValue", ":", ":", "Big", "(", "id", ")", ")", "=", ">", "{", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "NatLit", ","]), .expr, .fixed (tokens [",", "id", ".", "0", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ")", "}"])]
def strTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Str", "(", "s", ")", "=", ">", "(", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "StrLit", ","]), .expr, .fixed (tokens [",", "s", ".", "0", ",", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [")", ",", "none", ")", ","])]
def mdataTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "MData", "(", "m", ",", "e", ")", "=", ">", "{", "let", "ne", "=", "&", "env", ".", "e", "(", "e", ")", ";", "let", "n", "=", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "MData", ","]), .expr, .fixed (tokens [",", "m", ".", "0", ",", "e", ".", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [",", ")", ";", "(", "n", ",", "none", ")", "}"])]
def projTemplate : List Part := [.fixed (tokens ["ExprView", ":", ":", "Proj", "(", "s", ",", "i", ",", "e", ")", "=", ">", "{", "let", "ne", "=", "&", "env", ".", "e", "(", "e", ")", ";", "let", "n", "=", "Self", ":", ":", "make", "(", "ExprKind", ":", ":", "Proj", ","]), .expr, .fixed (tokens [",", "i", ",", "e", ".", "0", ","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [","]), .expr, .fixed (tokens [",", ")", ";", "(", "n", ",", "Cold", ":", ":", "proj", "(", "s", ")", ")", "}", "}", "}"])]
def levelFlagsTemplate : List Part := [.fixed (tokens ["fn", "level_flags_to_expr", "(", "f", ":", "u8", ")", "-", ">", "u8", "{", "let", "mut", "r", "=", "0", ";", "if"]), .expr, .fixed (tokens ["{", "r", "|", "="]), .expr, .fixed (tokens [";", "}", "if"]), .expr, .fixed (tokens ["{", "r", "|", "="]), .expr, .fixed (tokens [";", "}", "r", "}"])]

def bvarExprs : List MExpr :=
  [.satAdd1 (.ref .index),.ite (.lt (.ref .index) (.num supportMax)) (.shl (.num 1) (.ref .index)) (.num supportNone),
    .bool false,.num 0,.ref .lbr,.ref .sup]
def fvarExprs : List MExpr :=
  [.eq (.band (.ref .rawFVar) (.num halfWord)) (.num 0),
   .bor (.num 1) (.ite (.ref .own) (.num 32) (.num 0)),.bool false,.ref .flags,.num 0,.num 0]
def mvarExprs : List MExpr := [.bool false,.num 2,.num 0,.num 0]
def levelExprs : List MExpr := [.levelConvert (.ref .levelFlags),.bool false,.ref .flags,.num 0,.num 0]
def letExprs : List MExpr :=
  [.bor (.bor (.flags .a) (.flags .b)) (.flags .c),.max (.wider .a .b) (.under (.range .c)),
    .ref .nondep,.ref .flags,.ref .lbr,.num supportNone]
def plainExprs (extra : Bool) : List MExpr := [.bool extra,.num 0,.num 0,.num 0]
def passExprs : List MExpr := [.bool false,.flags .a,.range .a,.parent .a]
def flagExprs : List MExpr :=
  [.ne (.band (.ref .flagInput) (.num 1)) (.num 0),.num 8,
   .ne (.band (.ref .flagInput) (.num 2)) (.num 0),.num 4]

end RustOther
