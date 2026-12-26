import OtherGrammar
import ExactLevelFlags
import KernelLevels.Right
namespace RustLevelFlags
open KernelLevels
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

abbrev Tok := List Nat
def tok := RustOther.tok
def tokens := RustOther.tokens
def expect := RustOther.expect
def flush := RustOther.flush

def lexAux : List Nat→List Nat→List Tok→Option (List Tok)
  | [],pending,rev => some (flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then lexAux cs [] (flush pending rev)
    else if c∈[40,41,123,125,44,46,58,59,38,124,61,62,60,45,43,63,91,93] then lexAux cs [] ([c]::flush pending rev)
    else none

def lex (src : List Nat) : Option (List Tok) := lexAux src [] []

inductive FlagExpr where
  | num (n : Nat)
  | childA
  | childB
  | item
  | bor (a b : FlagExpr)
deriving DecidableEq, Repr

def parseAtom : List Tok→Option (FlagExpr×List Tok)
  | t::ts =>
    if t=tok "0" then some (.num 0,ts)
    else if t=tok "LEVEL_HAS_PARAM" then some (.num 1,ts)
    else if t=tok "LEVEL_HAS_MVAR" then some (.num 2,ts)
    else if t=tok "f" then some (.childA,ts)
    else if t=tok "fx" then some (.childA,ts)
    else if t=tok "fy" then some (.childB,ts)
    else none
  | [] => none

def parseFlag (ts : List Tok) : Option (FlagExpr×List Tok) := do
  let (a,ts) ← parseAtom ts
  if let some rest := expect (tokens ["|"]) ts then do
    let (b,rest) ← parseAtom rest
    some (.bor a b,rest)
  else some (a,ts)

inductive Part where | fixed (ts : List Tok) | flags

def parseTemplate : List Part→List Tok→Option (List FlagExpr)
  | [],ts => if ts=[] then some [] else none
  | .fixed fs::rest,ts => do parseTemplate rest (← expect fs ts)
  | .flags::rest,ts => do
    let (e,ts) ← parseFlag ts
    pure (e::(← parseTemplate rest ts))

def parseFragment (template : List Part) (bytes : List Nat) : Option (List FlagExpr) := do
  parseTemplate template (← lex bytes)
def prefixTemplate : List Part := [.fixed (tokens ["pub", "fn", "build", "(", "v", ":", "LevelView", ",", "child", ":", "impl", "Fn", "(", "LevelId", ")", "-", ">", "(", "u64", ",", "u8", ")", ",", "name_hash", ":", "impl", "Fn", "(", "NameId", ")", "-", ">", "u64", ",", ")", "-", ">", "LevelNode", "{", "let", "(", "kind", ",", "a", ",", "b", ",", "hash", ",", "flags", ")", "=", "match", "v", "{"])]
def zeroTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "Zero", "=", ">", "return", "LevelNode", ":", ":", "ZERO", ","])]
def succTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "Succ", "(", "l", ")", "=", ">", "{", "let", "(", "h", ",", "f", ")", "=", "child", "(", "l", ")", ";", "(", "LevelKind", ":", ":", "Succ", ",", "l", ".", "0", ",", "0", ",", "hash", ":", ":", "hash1", "(", "SEED_LSUCC", ",", "h", ")", ","]), .flags, .fixed (tokens [")", "}"])]
def maxTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "Max", "(", "x", ",", "y", ")", "=", ">", "{", "let", "(", "(", "hx", ",", "fx", ")", ",", "(", "hy", ",", "fy", ")", ")", "=", "(", "child", "(", "x", ")", ",", "child", "(", "y", ")", ")", ";", "(", "LevelKind", ":", ":", "Max", ",", "x", ".", "0", ",", "y", ".", "0", ",", "hash", ":", ":", "hash2", "(", "SEED_LMAX", ",", "hx", ",", "hy", ")", ","]), .flags, .fixed (tokens [",", ")", "}"])]
def imaxTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "IMax", "(", "x", ",", "y", ")", "=", ">", "{", "let", "(", "(", "hx", ",", "fx", ")", ",", "(", "hy", ",", "fy", ")", ")", "=", "(", "child", "(", "x", ")", ",", "child", "(", "y", ")", ")", ";", "(", "LevelKind", ":", ":", "IMax", ",", "x", ".", "0", ",", "y", ".", "0", ",", "hash", ":", ":", "hash2", "(", "SEED_LIMAX", ",", "hx", ",", "hy", ")", ","]), .flags, .fixed (tokens [",", ")", "}"])]
def paramTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "Param", "(", "n", ")", "=", ">", "(", "LevelKind", ":", ":", "Param", ",", "n", ".", "0", ",", "0", ",", "hash", ":", ":", "hash1", "(", "SEED_LPARAM", ",", "name_hash", "(", "n", ")", ")", ","]), .flags, .fixed (tokens [",", ")", ","])]
def mvarTemplate : List Part := [.fixed (tokens ["LevelView", ":", ":", "MVar", "(", "n", ")", "=", ">", "(", "LevelKind", ":", ":", "MVar", ",", "n", ".", "0", ",", "0", ",", "hash", ":", ":", "hash1", "(", "SEED_LMVAR", ",", "name_hash", "(", "n", ")", ")", ","]), .flags, .fixed (tokens [",", ")", ",", "}", ";", "LevelNode", "{", "kind", ",", "flags", ",", "a", ",", "b", ",", "hash", ",", "}", "}"])]
def zeroConstTemplate : List Part := [.fixed (tokens ["const", "ZERO", ":", "LevelNode", "=", "LevelNode", "{", "kind", ":", "LevelKind", ":", ":", "Zero", ",", "flags", ":"]), .flags, .fixed (tokens [",", "a", ":", "0", ",", "b", ":", "0", ",", "hash", ":", "hash", ":", ":", "fmix64", "(", "SEED_LZERO", ")", ",", "}", ";"])]
def listCallTemplate : List Part := [.fixed (tokens ["fn", "levels_hash_flags", "<", "T", ":", "Terms", "+", "?", "Sized", ">", "(", "t", ":", "&", "T", ",", "ls", ":", "&", "[", "LevelId", "]", ")", "-", ">", "(", "u64", ",", "u8", ")", "{", "levels_hash_flags_with", "(", "ls", ".", "iter", "(", ")", ".", "map", "(", "|", "&", "l", "|", "{", "let", "n", "=", "t", ".", "level", "(", "l", ")", ";", "(", "n", ".", "hash", ",", "n", ".", "flags", ")", "}", ")", ")", "}"])]
def listFlagsTemplate : List Part := [.fixed (tokens ["fn", "levels_hash_flags_with", "(", "ls", ":", "impl", "IntoIterator", "<", "Item", "=", "(", "u64", ",", "u8", ")", ">", ")", "-", ">", "(", "u64", ",", "u8", ")", "{", "let", "mut", "flags", "="]), .flags, .fixed (tokens [";", "let", "h", "=", "crate", ":", ":", "hash", ":", ":", "list_hash", "(", "0x4c4c", ",", "ls", ".", "into_iter", "(", ")", ".", "map", "(", "|", "(", "h", ",", "f", ")", "|", "{", "flags", "|", "="]), .flags, .fixed (tokens [";", "h", "}", ")", ",", ")", ";", "(", "h", ",", "flags", ")", "}"])]
def listHashTemplate : List Part := [.fixed (tokens ["fn", "list_hash", "(", "seed", ":", "u64", ",", "items", ":", "impl", "IntoIterator", "<", "Item", "=", "u64", ">", ")", "-", ">", "u64", "{", "let", "mut", "h", "=", "seed", ";", "let", "mut", "n", "=", "0u64", ";", "for", "v", "in", "items", "{", "h", "=", "fold", "(", "h", ",", "v", ")", ";", "n", "+", "=", "1", ";", "}", "fmix64", "(", "fold", "(", "h", ",", "n", ")", ")", "}"])]

theorem level_prefix_parse : parseFragment prefixTemplate ExactLevelFlags.prefixRust=some [] := by rfl
theorem level_zero_parse : parseFragment zeroTemplate ExactLevelFlags.zeroRust=some [] := by rfl
theorem level_succ_parse : parseFragment succTemplate ExactLevelFlags.succRust=some [.childA] := by rfl
theorem level_max_parse : parseFragment maxTemplate ExactLevelFlags.maxRust=some [.bor .childA .childB] := by rfl
theorem level_imax_parse : parseFragment imaxTemplate ExactLevelFlags.imaxRust=some [.bor .childA .childB] := by rfl
theorem level_param_parse : parseFragment paramTemplate ExactLevelFlags.paramRust=some [.num 1] := by rfl
theorem level_mvar_parse : parseFragment mvarTemplate ExactLevelFlags.mvarRust=some [.num 2] := by rfl
theorem level_zero_const_parse : parseFragment zeroConstTemplate ExactLevelFlags.zeroConstRust=some [.num 0] := by rfl
theorem list_call_parse : parseFragment listCallTemplate ExactLevelFlags.listCallRust=some [] := by rfl
theorem list_flags_parse : parseFragment listFlagsTemplate ExactLevelFlags.listFlagsRust=some [.num 0,.childA] := by rfl
theorem list_hash_parse : parseFragment listHashTemplate ExactLevelFlags.listHashRust=some [] := by rfl

def evalFlag (a b : Nat) : FlagExpr→Nat
  | .num n => n | .childA | .item => a | .childB => b
  | .bor x y => evalFlag a b x ||| evalFlag a b y

def executeFlag (template : List Part) (src : List Nat) (a b : Nat) : Option Nat := do
  let [e] ← parseFragment template src | none
  some (evalFlag a b e)

theorem level_zero_source : executeFlag zeroConstTemplate ExactLevelFlags.zeroConstRust 0 0=some 0 := by
  simp [executeFlag,level_zero_const_parse,evalFlag]
theorem level_succ_source (a : Nat) : executeFlag succTemplate ExactLevelFlags.succRust a 0=some a := by
  simp [executeFlag,level_succ_parse,evalFlag]
theorem level_max_source (a b : Nat) : executeFlag maxTemplate ExactLevelFlags.maxRust a b=some (a|||b) := by
  simp [executeFlag,level_max_parse,evalFlag]
theorem level_imax_source (a b : Nat) : executeFlag imaxTemplate ExactLevelFlags.imaxRust a b=some (a|||b) := by
  simp [executeFlag,level_imax_parse,evalFlag]
theorem level_param_source : executeFlag paramTemplate ExactLevelFlags.paramRust 0 0=some 1 := by
  simp [executeFlag,level_param_parse,evalFlag]
theorem level_mvar_source : executeFlag mvarTemplate ExactLevelFlags.mvarRust 0 0=some 2 := by
  simp [executeFlag,level_mvar_parse,evalFlag]

/-- Finite source for-loop semantics: the parsed actual list_hash loop visits
every item; only the map closure's flag side effect is observed here. Hash
arithmetic/count/iterator runtime correctness are separate obligations. -/
def consumeFor (body : Nat→Nat→Nat) (acc : Nat) : List Nat→Nat
  | [] => acc
  | f::fs => consumeFor body (body acc f) fs

def executeListFlags (flags : List Nat) : Option Nat := do
  let [] ← parseFragment listCallTemplate ExactLevelFlags.listCallRust | none
  let [] ← parseFragment listHashTemplate ExactLevelFlags.listHashRust | none
  let [init,item] ← parseFragment listFlagsTemplate ExactLevelFlags.listFlagsRust | none
  some (consumeFor (fun acc f => acc ||| evalFlag f 0 item) (evalFlag 0 0 init) flags)

theorem consume_for_fold (body : Nat→Nat→Nat) (acc : Nat) (flags : List Nat) :
    consumeFor body acc flags=flags.foldl body acc := by
  induction flags generalizing acc <;> simp [consumeFor, *]

theorem list_flags_source (flags : List Nat) :
    executeListFlags flags=some (flags.foldl (·|||·) 0) := by
  simp [executeListFlags,list_call_parse,list_hash_parse,list_flags_parse,evalFlag,consume_for_fold]

#print axioms level_prefix_parse
#print axioms level_zero_parse
#print axioms level_succ_parse
#print axioms level_max_parse
#print axioms level_imax_parse
#print axioms level_param_parse
#print axioms level_mvar_parse
#print axioms level_zero_const_parse
#print axioms list_call_parse
#print axioms list_flags_parse
#print axioms list_hash_parse
#print axioms level_zero_source
#print axioms level_succ_source
#print axioms level_max_source
#print axioms level_imax_source
#print axioms level_param_source
#print axioms level_mvar_source
#print axioms list_flags_source
end RustLevelFlags
