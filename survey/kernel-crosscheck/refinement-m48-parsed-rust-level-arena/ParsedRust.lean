import Lean
import ExactSource
import KernelLevels.Right
namespace RustLevel
open KernelLevels
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

/-- Actual ASCII-byte parser for a deliberately restricted Rust grammar.
Unsupported bytes, keywords, statement forms and calls fail closed. -/
inductive Tok where
  | fnK | selfK | levelId | boolK | matchK | viewK | levelViewK
  | zero | succ | max | imax | param | mvar
  | normal | nonzero | l | a | b | wild | t | f
  | lp | rp | lb | rb | comma | dot | colon | amp | bar | eq | minus | gt
deriving DecidableEq, Repr

def word : List Nat→Option Tok
  | [102, 110] => some .fnK
  | [115, 101, 108, 102] => some .selfK
  | [76, 101, 118, 101, 108, 73, 100] => some .levelId
  | [98, 111, 111, 108] => some .boolK
  | [109, 97, 116, 99, 104] => some .matchK
  | [108, 101, 118, 101, 108, 95, 118, 105, 101, 119] => some .viewK
  | [76, 101, 118, 101, 108, 86, 105, 101, 119] => some .levelViewK
  | [90, 101, 114, 111] => some .zero
  | [83, 117, 99, 99] => some .succ
  | [77, 97, 120] => some .max
  | [73, 77, 97, 120] => some .imax
  | [80, 97, 114, 97, 109] => some .param
  | [77, 86, 97, 114] => some .mvar
  | [110, 111, 114, 109, 97, 108, 105, 122, 101, 115, 95, 116, 111, 95, 122, 101, 114, 111] => some .normal
  | [105, 115, 95, 110, 111, 116, 95, 122, 101, 114, 111] => some .nonzero
  | [108] => some .l
  | [97] => some .a
  | [98] => some .b
  | [95] => some .wild
  | [116, 114, 117, 101] => some .t
  | [102, 97, 108, 115, 101] => some .f
  | _ => none

def punct : Nat→Option Tok
  | 40 => some .lp
  | 41 => some .rp
  | 123 => some .lb
  | 125 => some .rb
  | 44 => some .comma
  | 46 => some .dot
  | 58 => some .colon
  | 38 => some .amp
  | 124 => some .bar
  | 61 => some .eq
  | 45 => some .minus
  | 62 => some .gt
  | _ => none

def isWord (x : Nat) : Bool :=
  decide (65≤x ∧ x≤90) || decide (97≤x ∧ x≤122) || decide (48≤x ∧ x≤57) || decide (x=95)

def isSpace (x : Nat) : Bool := x==32 || x==10 || x==13 || x==9

def flush (pending : List Nat) (rev : List Tok) : Option (List Tok) :=
  match pending with
  | [] => some rev
  | _ => do pure ((← word pending.reverse)::rev)

def lexAux : List Nat→List Nat→List Tok→Option (List Tok)
  | [],pending,rev => do pure (← flush pending rev).reverse
  | c::cs,pending,rev =>
    if isWord c then lexAux cs (c::pending) rev
    else if isSpace c then do lexAux cs [] (← flush pending rev)
    else do
      let tok ← punct c
      lexAux cs [] (tok::(← flush pending rev))

def lex (src : List Nat) : Option (List Tok) := lexAux src [] []

inductive Tag where | zero | succ | max | imax | param | mvar
deriving DecidableEq, Repr
inductive Var where | a | b | wild
deriving DecidableEq, Repr
inductive Func where | normal | nonzero
deriving DecidableEq, Repr

def parseTag : Tok→Option Tag
  | .zero => some .zero | .succ => some .succ | .max => some .max
  | .imax => some .imax | .param => some .param | .mvar => some .mvar
  | _ => none
def parseVar : Tok→Option Var
  | .a => some .a | .b => some .b | .wild => some .wild | _ => none
def parseFunc : Tok→Option Func
  | .normal => some .normal | .nonzero => some .nonzero | _ => none

structure Pat where
  tag : Tag
  vars : List Var
deriving DecidableEq, Repr
inductive Ast where
  | lit (b : Bool)
  | call (fn : Func) (arg : Var)
  | andE (a b : Ast)
  | orE (a b : Ast)
deriving DecidableEq, Repr
structure Arm where
  patterns : List Pat
  rhs : Ast
deriving DecidableEq, Repr
structure Proc where
  name : Func
  arms : List Arm
deriving DecidableEq, Repr

def parseArgs : List Tok→Option (List Var×List Tok)
  | .lp::a::.comma::b::.rp::rest => do pure ([← parseVar a,← parseVar b],rest)
  | .lp::a::.rp::rest => do pure ([← parseVar a],rest)
  | .lp::_ => none
  | rest => some ([],rest)

def parsePat : List Tok→Option (Pat×List Tok)
  | .levelViewK::.colon::.colon::ctor::rest => do
    let tag ← parseTag ctor
    let (vars,tail) ← parseArgs rest
    let n := match tag with
      | .zero => 0 | .succ | .param | .mvar => 1 | .max | .imax => 2
    if vars.length=n then some (⟨tag,vars⟩,tail) else none
  | _ => none

def parsePatterns : Nat→List Tok→Option (List Pat×List Tok)
  | 0,_ => none
  | fuel+1,tokens => do
    let (p,rest) ← parsePat tokens
    match rest with
    | .bar::tail =>
      let (ps,tail) ← parsePatterns fuel tail
      some (p::ps,tail)
    | _ => some ([p],rest)

def parseAtom : List Tok→Option (Ast×List Tok)
  | .t::rest => some (.lit true,rest)
  | .f::rest => some (.lit false,rest)
  | .selfK::.dot::f::.lp::v::.rp::rest => do pure (.call (← parseFunc f) (← parseVar v),rest)
  | _ => none

def parseExpr (tokens : List Tok) : Option (Ast×List Tok) := do
  let (a,rest) ← parseAtom tokens
  match rest with
  | .amp::.amp::tail =>
    let (b,tail) ← parseAtom tail
    some (.andE a b,tail)
  | .bar::.bar::tail =>
    let (b,tail) ← parseAtom tail
    some (.orE a b,tail)
  | _ => some (a,rest)

def parseArm (tokens : List Tok) : Option (Arm×List Tok) := do
  let (ps,rest) ← parsePatterns tokens.length tokens
  let .eq::.gt::tail := rest | none
  let (e,rest) ← parseExpr tail
  let .comma::rest := rest | none
  some (⟨ps,e⟩,rest)

def parseArms : Nat→List Tok→Option (List Arm×List Tok)
  | 0,_ => none
  | _, .rb::tail => some ([],tail)
  | fuel+1,tokens => do
    let (a,rest) ← parseArm tokens
    let (restArms,tail) ← parseArms fuel rest
    some (a::restArms,tail)

def parseProcTokens (tokens : List Tok) : Option Proc := do
  let .fnK::f::.lp::.amp::.selfK::.comma::.l::.colon::.levelId::.rp::.minus::.gt::.boolK::.lb::
      .matchK::.selfK::.dot::.viewK::.lp::.l::.rp::.lb::tail := tokens | none
  let f ← parseFunc f
  let (arms,tail) ← parseArms tail.length tail
  if tail=[.rb] then some ⟨f,arms⟩ else none

def parseProc (src : List Nat) : Option Proc := do
  parseProcTokens (← lex src)

def normalProg : Proc :=
  ⟨.normal,[
    ⟨[⟨.zero,[]⟩],.lit true⟩,
    ⟨[⟨.param,[.wild]⟩,⟨.mvar,[.wild]⟩,⟨.succ,[.wild]⟩],.lit false⟩,
    ⟨[⟨.max,[.a,.b]⟩],.andE (.call .normal .a) (.call .normal .b)⟩,
    ⟨[⟨.imax,[.wild,.b]⟩],.call .normal .b⟩]⟩

def nonzeroProg : Proc :=
  ⟨.nonzero,[
    ⟨[⟨.zero,[]⟩,⟨.param,[.wild]⟩,⟨.mvar,[.wild]⟩],.lit false⟩,
    ⟨[⟨.succ,[.wild]⟩],.lit true⟩,
    ⟨[⟨.max,[.a,.b]⟩],.orE (.call .nonzero .a) (.call .nonzero .b)⟩,
    ⟨[⟨.imax,[.wild,.b]⟩],.call .nonzero .b⟩]⟩

theorem actual_normal_parse : parseProc ExactSource.normalizesToZeroRust=some normalProg := by rfl
theorem actual_nonzero_parse : parseProc ExactSource.isNotZeroRust=some nonzeroProg := by rfl
inductive Payload where | lev (l : Level) | name (n : Nat)
deriving DecidableEq, Repr

def view : Level→Tag×List Payload
  | .zero => (.zero,[])
  | .succ a => (.succ,[.lev a])
  | .max a b => (.max,[.lev a,.lev b])
  | .imax a b => (.imax,[.lev a,.lev b])
  | .param n => (.param,[.name n])
  | .mvar n => (.mvar,[.name n])

abbrev Bindings := List (Var×Payload)
def bindPat (p : Pat) (l : Level) : Option Bindings :=
  let (tag,fields) := view l
  if p.tag=tag ∧ p.vars.length=fields.length then
    some ((p.vars.zip fields).filter (fun x => decide (x.1≠.wild)))
  else none

def matchPatterns : List Pat→Level→Option Bindings
  | [],_ => none
  | p::ps,l => match bindPat p l with
    | some bs => some bs
    | none => matchPatterns ps l

def findArm : List Arm→Level→Option (Ast×Bindings)
  | [],_ => none
  | a::rest,l => match matchPatterns a.patterns l with
    | some bs => some (a.rhs,bs)
    | none => findArm rest l

def lookup (bs : Bindings) (v : Var) : Option Payload :=
  (bs.find? (fun x => decide (x.1=v))).map Prod.snd

/-- Actual semantics of the selected Rust grammar: exact match dispatch,
literal Bool, recursion on a bound level child, and short-circuit operators.
Unsupported name or field payload rejects. -/
def evalAst (call : Func→Var→Option Bool) : Ast→Option Bool
  | .lit b => some b
  | .call f v => call f v
  | .andE a b => do
    if (← evalAst call a) then evalAst call b else some false
  | .orE a b => do
    if (← evalAst call a) then some true else evalAst call b

def execute (p : Proc) : Nat→Level→Option Bool
  | 0,_ => none
  | fuel+1,l => do
    let (ast,bs) ← findArm p.arms l
    evalAst (fun f v => do
      if f=p.name then
        let some (.lev child) := lookup bs v | none
        execute p fuel child
      else none) ast

def rank : Level→Nat
  | .succ a => rank a+1
  | .max a b | .imax a b => max (rank a) (rank b)+1
  | _ => 1

-- Exact executable branch equations derived by reduction of the parsed AST.
theorem normal_max (fuel : Nat) (a b : Level) :
    execute normalProg (fuel+1) (.max a b)=(do
      if (← execute normalProg fuel a) then execute normalProg fuel b else some false) := by rfl
theorem normal_imax (fuel : Nat) (a b : Level) :
    execute normalProg (fuel+1) (.imax a b)=execute normalProg fuel b := by rfl
theorem nonzero_max (fuel : Nat) (a b : Level) :
    execute nonzeroProg (fuel+1) (.max a b)=(do
      if (← execute nonzeroProg fuel a) then some true else execute nonzeroProg fuel b) := by rfl
theorem nonzero_imax (fuel : Nat) (a b : Level) :
    execute nonzeroProg (fuel+1) (.imax a b)=execute nonzeroProg fuel b := by rfl

theorem execute_normal_model (l : Level) (fuel : Nat) (h : rank l≤fuel) :
    execute normalProg fuel l=some (normalizesToZero l) := by
  induction l generalizing fuel <;> cases fuel
  all_goals try (simp [rank] at h <;> omega)
  all_goals try rfl
  case max.succ a b ha hb fuel =>
    have haa : rank a≤fuel := by simp [rank] at h; omega
    have hbb : rank b≤fuel := by simp [rank] at h; omega
    rw [normal_max,ha fuel haa]
    cases hz : normalizesToZero a <;> simp [hz,hb fuel hbb,normalizesToZero]
  case imax.succ a b ha hb fuel =>
    rw [normal_imax]
    apply hb
    simp [rank] at h; omega

theorem execute_nonzero_model (l : Level) (fuel : Nat) (h : rank l≤fuel) :
    execute nonzeroProg fuel l=some (isNotZero l) := by
  induction l generalizing fuel <;> cases fuel
  all_goals try (simp [rank] at h <;> omega)
  all_goals try rfl
  case max.succ a b ha hb fuel =>
    have haa : rank a≤fuel := by simp [rank] at h; omega
    have hbb : rank b≤fuel := by simp [rank] at h; omega
    rw [nonzero_max,ha fuel haa]
    cases hz : isNotZero a <;> simp [hz,hb fuel hbb,isNotZero]
  case imax.succ a b ha hb fuel =>
    rw [nonzero_imax]
    apply hb
    simp [rank] at h; omega

def executeSource (src : List Nat) (fuel : Nat) (l : Level) : Option Bool := do
  let p ← parseProc src
  execute p fuel l

theorem exact_source_normal_sound (l : Level) (fuel : Nat) (h : rank l≤fuel) :
    executeSource ExactSource.normalizesToZeroRust fuel l=some (normalizesToZero l) := by
  simp [executeSource,actual_normal_parse,execute_normal_model l fuel h]

theorem exact_source_nonzero_sound (l : Level) (fuel : Nat) (h : rank l≤fuel) :
    executeSource ExactSource.isNotZeroRust fuel l=some (isNotZero l) := by
  simp [executeSource,actual_nonzero_parse,execute_nonzero_model l fuel h]

theorem actual_source_normal_implies_zero (l : Level) (fuel : Nat) (h : rank l≤fuel)
    (ok : executeSource ExactSource.normalizesToZeroRust fuel l=some true) (ρ : Values) :
    l.eval ρ=0 := by
  rw [exact_source_normal_sound _ _ h] at ok
  exact normalizesToZero_right ρ (Option.some.inj ok)

theorem actual_source_nonzero_implies_positive (l : Level) (fuel : Nat) (h : rank l≤fuel)
    (ok : executeSource ExactSource.isNotZeroRust fuel l=some true) (ρ : Values) :
    0<l.eval ρ := by
  rw [exact_source_nonzero_sound _ _ h] at ok
  exact isNotZero_right ρ (Option.some.inj ok)

#print axioms actual_normal_parse
#print axioms actual_nonzero_parse
#print axioms exact_source_normal_sound
#print axioms exact_source_nonzero_sound
#print axioms actual_source_normal_implies_zero
#print axioms actual_source_nonzero_implies_positive


/-- Even when a short-circuit return uses less than whole-tree rank fuel, any
successful answer is semantically correct. Rank bounds prove totality, not an
assumption needed for positive soundness. -/
theorem execute_normal_any_fuel (fuel : Nat) (l : Level) (b : Bool)
    (h : execute normalProg fuel l=some b) : normalizesToZero l=b := by
  induction fuel generalizing l b with
  | zero => simp [execute] at h
  | succ fuel ih =>
    cases l
    all_goals try exact (Option.some.inj h)
    case max a c =>
      rw [normal_max] at h
      cases ha : execute normalProg fuel a with
      | none => simp [ha] at h
      | some x =>
        have hx := ih a x ha
        cases x
        · simp [ha] at h
          simp [normalizesToZero,hx,h]
        · simp [ha] at h
          have hc := ih c b h
          simp [normalizesToZero,hx,hc]
    case imax a c =>
      rw [normal_imax] at h
      exact ih c b h

theorem execute_nonzero_any_fuel (fuel : Nat) (l : Level) (b : Bool)
    (h : execute nonzeroProg fuel l=some b) : isNotZero l=b := by
  induction fuel generalizing l b with
  | zero => simp [execute] at h
  | succ fuel ih =>
    cases l
    all_goals try exact (Option.some.inj h)
    case max a c =>
      rw [nonzero_max] at h
      cases ha : execute nonzeroProg fuel a with
      | none => simp [ha] at h
      | some x =>
        have hx := ih a x ha
        cases x
        · simp [ha] at h
          have hc := ih c b h
          simp [isNotZero,hx,hc]
        · simp [ha] at h
          simp [isNotZero,hx,h]
    case imax a c =>
      rw [nonzero_imax] at h
      exact ih c b h

theorem actual_source_normal_result (srcFuel : Nat) (l : Level) (b : Bool)
    (h : executeSource ExactSource.normalizesToZeroRust srcFuel l=some b) :
    normalizesToZero l=b := by
  have hx : execute normalProg srcFuel l=some b := by
    simpa [executeSource,actual_normal_parse] using h
  exact execute_normal_any_fuel _ _ _ hx

theorem actual_source_nonzero_result (srcFuel : Nat) (l : Level) (b : Bool)
    (h : executeSource ExactSource.isNotZeroRust srcFuel l=some b) :
    isNotZero l=b := by
  have hx : execute nonzeroProg srcFuel l=some b := by
    simpa [executeSource,actual_nonzero_parse] using h
  exact execute_nonzero_any_fuel _ _ _ hx

/-- Actual operator mutation: interpretation follows parsed bytes, not a
hardcoded externally chosen algorithm for the function name. -/
def mutateAnd : List Nat→List Nat
  | 38::38::rest => 124::124::rest
  | x::xs => x::mutateAnd xs
  | [] => []
example : executeSource ExactSource.normalizesToZeroRust 5 (.max .zero (.succ .zero))=some false := by rfl
example : executeSource (mutateAnd ExactSource.normalizesToZeroRust) 5 (.max .zero (.succ .zero))=some true := by rfl
example : parseProc (ExactSource.normalizesToZeroRust++[64])=none := by rfl

#print axioms actual_source_normal_result
#print axioms actual_source_nonzero_result
end RustLevel
