import Lean
import WordRust
import ParsedArena
import ExactBuild
namespace RustBuild
open SleanMetadata RustWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

inductive Tok where
  | fnK | wider | selfK | o | exprNode | lbr | u32 | matchK | maxK | lbrLarge | range | k | fromK
  | supportParent | ifK | elseK | zero | sup | under | maxVal | satSub | one | supUnder | supportNoneK | x
  | buildApp | buildBinder | f | a | t | b | exprId | env | implK | nodeEnv | kind | exprKind | letK
  | nf | na | nt | nb | e | flags | selfTy | makeK | app | falseK | supVar
  | lp | rp | lb | rb | comma | colon | semi | dot | gt | lt | eq | bar | amp | minus
deriving DecidableEq, Repr

def word : List Nat→Option Tok
  | [102, 110] => some .fnK
  | [119, 105, 100, 101, 114] => some .wider
  | [115, 101, 108, 102] => some .selfK
  | [111] => some .o
  | [69, 120, 112, 114, 78, 111, 100, 101] => some .exprNode
  | [108, 98, 114] => some .lbr
  | [117, 51, 50] => some .u32
  | [109, 97, 116, 99, 104] => some .matchK
  | [109, 97, 120] => some .maxK
  | [76, 66, 82, 95, 76, 65, 82, 71, 69] => some .lbrLarge
  | [108, 111, 111, 115, 101, 95, 98, 118, 97, 114, 95, 114, 97, 110, 103, 101] => some .range
  | [107] => some .k
  | [102, 114, 111, 109] => some .fromK
  | [115, 117, 112, 112, 111, 114, 116, 95, 102, 111, 114, 95, 112, 97, 114, 101, 110, 116] => some .supportParent
  | [105, 102] => some .ifK
  | [101, 108, 115, 101] => some .elseK
  | [48] => some .zero
  | [115, 117, 112] => some .sup
  | [108, 98, 114, 95, 117, 110, 100, 101, 114] => some .under
  | [77, 65, 88] => some .maxVal
  | [115, 97, 116, 117, 114, 97, 116, 105, 110, 103, 95, 115, 117, 98] => some .satSub
  | [49] => some .one
  | [115, 117, 112, 112, 111, 114, 116, 95, 117, 110, 100, 101, 114] => some .supUnder
  | [83, 85, 80, 80, 79, 82, 84, 95, 78, 79, 78, 69] => some .supportNoneK
  | [120] => some .x
  | [98, 117, 105, 108, 100, 95, 97, 112, 112] => some .buildApp
  | [98, 117, 105, 108, 100, 95, 98, 105, 110, 100, 101, 114] => some .buildBinder
  | [102] => some .f
  | [97] => some .a
  | [116] => some .t
  | [98] => some .b
  | [69, 120, 112, 114, 73, 100] => some .exprId
  | [101, 110, 118] => some .env
  | [105, 109, 112, 108] => some .implK
  | [78, 111, 100, 101, 69, 110, 118] => some .nodeEnv
  | [107, 105, 110, 100] => some .kind
  | [69, 120, 112, 114, 75, 105, 110, 100] => some .exprKind
  | [108, 101, 116] => some .letK
  | [110, 102] => some .nf
  | [110, 97] => some .na
  | [110, 116] => some .nt
  | [110, 98] => some .nb
  | [101] => some .e
  | [102, 108, 97, 103, 115] => some .flags
  | [83, 101, 108, 102] => some .selfTy
  | [109, 97, 107, 101] => some .makeK
  | [65, 112, 112] => some .app
  | [102, 97, 108, 115, 101] => some .falseK
  | _ => none

def punct : Nat→Option Tok
  | 40 => some .lp
  | 41 => some .rp
  | 123 => some .lb
  | 125 => some .rb
  | 44 => some .comma
  | 58 => some .colon
  | 59 => some .semi
  | 46 => some .dot
  | 62 => some .gt
  | 60 => some .lt
  | 61 => some .eq
  | 124 => some .bar
  | 38 => some .amp
  | 45 => some .minus
  | _ => none

def flush (pending : List Nat) (rev : List Tok) : Option (List Tok) :=
  match pending with
  | [] => some rev
  | _ => do pure ((← word pending.reverse)::rev)
def lexAux : List Nat→List Nat→List Tok→Option (List Tok)
  | [],pending,rev => do pure (← flush pending rev).reverse
  | c::cs,pending,rev =>
    if RustWord.isWord c then lexAux cs (c::pending) rev
    else if RustWord.isSpace c then do lexAux cs [] (← flush pending rev)
    else do lexAux cs [] ((← punct c)::(← flush pending rev))
def lex (src : List Nat) : Option (List Tok) := lexAux src [] []

inductive Child where | first | second
deriving DecidableEq, Repr
inductive HExpr where
  | num (n : Nat)
  | lbr (c : Child)
  | sup (c : Child)
  | flags (c : Child)
  | range (c : Child)
  | parent (c : Child)
  | wider
  | k
  | x
  | max (a b : HExpr)
  | bor (a b : HExpr)
  | under (a : HExpr)
  | supUnder (a : HExpr)
  | satSub1 (a : HExpr)
  | shr1 (a : HExpr)
  | ifEq (a b yes no : HExpr)
  | bindK (value body : HExpr)
deriving DecidableEq, Repr

def child : Tok→Option Child
  | .selfK => some .first | .o => some .second
  | .nf => some .first | .na => some .second
  | .nt => some .first | .nb => some .second
  | _ => none

mutual
def parseAtom : Nat→List Tok→Option (HExpr×List Tok)
  | 0,_ => none
  | n+1,.under::.lp::ts => do
    let (e,ts) ← parseExpr n ts
    let .rp::ts := ts | none
    some (.under e,ts)
  | n+1,.supUnder::.lp::ts => do
    let (e,ts) ← parseExpr n ts
    let .rp::ts := ts | none
    some (.supUnder e,ts)
  | n+1,.u32::.colon::.colon::.fromK::.lp::ts => do
    let (e,ts) ← parseExpr n ts
    let .rp::ts := ts | none
    some (e,ts)
  | _+1,.u32::.colon::.colon::.maxVal::ts => some (.num wordMax,ts)
  | _+1,.lbrLarge::ts => some (.num lbrLarge,ts)
  | _+1,.supportNoneK::ts => some (.num supportNone,ts)
  | _+1,.zero::ts => some (.num 0,ts)
  | _+1,.k::.dot::.satSub::.lp::.one::.rp::ts => some (.satSub1 .k,ts)
  | _+1,.x::.gt::.gt::.one::ts => some (.shr1 .x,ts)
  | _+1,.k::ts => some (.k,ts)
  | _+1,.x::ts => some (.x,ts)
  | _+1,c::.dot::.lbr::ts => do pure (.lbr (← child c),ts)
  | _+1,c::.dot::.sup::ts => do pure (.sup (← child c),ts)
  | _+1,c::.dot::.flags::.lp::.rp::ts => do pure (.flags (← child c),ts)
  | _+1,c::.dot::.range::.lp::.rp::ts => do pure (.range (← child c),ts)
  | _+1,c::.dot::.supportParent::.lp::.rp::ts => do pure (.parent (← child c),ts)
  | _+1,a::.dot::.wider::.lp::b::.rp::ts => do
    if (← child a)=.first ∧ (← child b)=.second then some (.wider,ts) else none
  | _,_ => none
def parseExpr : Nat→List Tok→Option (HExpr×List Tok)
  | 0,_ => none
  | n+1,.ifK::ts => do
    let (a,ts) ← parseExpr n ts
    let .eq::.eq::ts := ts | none
    let (b,ts) ← parseExpr n ts
    let .lb::ts := ts | none
    let (yes,ts) ← parseExpr n ts
    let .rb::.elseK::.lb::ts := ts | none
    let (no,ts) ← parseExpr n ts
    let .rb::ts := ts | none
    some (.ifEq a b yes no,ts)
  | n+1,ts => do
    let (a,ts) ← parseAtom n ts
    match ts with
    | .bar::ts => do
      let (b,ts) ← parseExpr n ts
      some (.bor a b,ts)
    | .dot::.maxK::.lp::ts => do
      let (b,ts) ← parseExpr n ts
      let .rp::ts := ts | none
      some (.max a b,ts)
    | _ => some (a,ts)
end

def parseMethodTokens (name : Tok) (ts : List Tok) : Option HExpr := do
  let body ← match name,ts with
    | .supportParent,.fnK::.supportParent::.lp::.amp::.selfK::.rp::.minus::.gt::.u32::.lb::ts => some ts
    | .under,.fnK::.under::.lp::.k::.colon::.u32::.rp::.minus::.gt::.u32::.lb::ts => some ts
    | .supUnder,.fnK::.supUnder::.lp::.x::.colon::.u32::.rp::.minus::.gt::.u32::.lb::ts => some ts
    | _,_ => none
  let (expr,tail) ← parseExpr body.length body
  if tail=[.rb] then some expr else none

def parseMethod (name : Tok) (src : List Nat) : Option HExpr := do
  parseMethodTokens name (← lex src)

def parseWider (src : List Nat) : Option HExpr := do
  let ts ← lex src
  let .fnK::.wider::.lp::.amp::.selfK::.comma::.o::.colon::.amp::.exprNode::.rp::.minus::.gt::.u32::.lb::
       .matchK::ts := ts | none
  let (scrut,ts) ← parseExpr ts.length ts
  let .lb::.lbrLarge::.eq::.gt::ts := ts | none
  let (yes,ts) ← parseExpr ts.length ts
  let .comma::.k::.eq::.gt::ts := ts | none
  let (no,ts) ← parseExpr ts.length ts
  if ts=[.comma,.rb,.rb] then some (.bindK scrut (.ifEq .k (.num lbrLarge) yes no)) else none

def widerAst : HExpr := .bindK (.max (.lbr .first) (.lbr .second))
  (.ifEq .k (.num lbrLarge) (.max (.range .first) (.range .second)) .k)
def parentAst : HExpr := .ifEq (.lbr .first) (.num 0) (.num 0) (.sup .first)
def underAst : HExpr := .ifEq .k (.num wordMax) .k (.satSub1 .k)
def supUnderAst : HExpr := .ifEq .x (.num supportNone) .x (.shr1 .x)

theorem actual_wider_parse : parseWider ExactBuild.widerRust=some widerAst := by rfl
theorem actual_parent_parse : parseMethod .supportParent ExactBuild.parentRust=some parentAst := by rfl
theorem actual_under_parse : parseMethod .under ExactBuild.underRust=some underAst := by rfl
theorem actual_sup_under_parse : parseMethod .supUnder ExactBuild.supUnderRust=some supUnderAst := by rfl

structure BuilderAst where
  flags : HExpr
  range : HExpr
  support : HExpr
deriving DecidableEq, Repr

def parseBuilder (binder : Bool) (src : List Nat) : Option BuilderAst := do
  let ts ← lex src
  let body ← match binder,ts with
    | false,.fnK::.buildApp::.lp::.f::.colon::.exprId::.comma::.a::.colon::.exprId::.comma::.env::.colon::.amp::.implK::.nodeEnv::.rp::.minus::.gt::.exprNode::.lb::
        .letK::.lp::.nf::.comma::.na::.rp::.eq::.lp::.amp::.env::.dot::.e::.lp::.f::.rp::.comma::.amp::.env::.dot::.e::.lp::.a::.rp::.rp::.semi::ts => some ts
    | true,.fnK::.buildBinder::.lp::.kind::.colon::.exprKind::.comma::.t::.colon::.exprId::.comma::.b::.colon::.exprId::.comma::
        .env::.colon::.amp::.implK::.nodeEnv::.comma::.rp::.minus::.gt::.exprNode::.lb::
        .letK::.lp::.nt::.comma::.nb::.rp::.eq::.lp::.amp::.env::.dot::.e::.lp::.t::.rp::.comma::.amp::.env::.dot::.e::.lp::.b::.rp::.rp::.semi::ts => some ts
    | _,_ => none
  let .letK::.flags::.eq::ts := body | none
  let (flags,ts) ← parseExpr ts.length ts
  let .semi::.letK::.lbr::.eq::ts := ts | none
  let (range,ts) ← parseExpr ts.length ts
  let .semi::.letK::.sup::.eq::ts := ts | none
  let (support,ts) ← parseExpr ts.length ts
  let .semi::.selfTy::.colon::.colon::.makeK::.lp::ts := ts | none
  let expected := if binder then
        [.kind,.comma,.falseK,.comma,.t,.dot,.zero,.comma,.b,.dot,.zero,.comma,.flags,.comma,.lbr,.comma,.sup,.rp,.rb]
      else [.exprKind,.colon,.colon,.app,.comma,.falseK,.comma,.f,.dot,.zero,.comma,.a,.dot,.zero,.comma,.flags,.comma,.lbr,.comma,.sup,.rp,.rb]
  if ts=expected then some ⟨flags,range,support⟩ else none

def appAst : BuilderAst :=
  ⟨.bor (.flags .first) (.flags .second),.wider,.bor (.parent .first) (.parent .second)⟩
def binderAst : BuilderAst :=
  ⟨.bor (.flags .first) (.flags .second),.max (.range .first) (.under (.range .second)),
   .bor (.parent .first) (.supUnder (.parent .second))⟩

theorem actual_app_parse : parseBuilder false ExactBuild.appRust=some appAst := by rfl
theorem actual_binder_parse : parseBuilder true ExactBuild.binderRust=some binderAst := by rfl

#print axioms actual_wider_parse
#print axioms actual_parent_parse
#print axioms actual_under_parse
#print axioms actual_sup_under_parse
#print axioms actual_app_parse
#print axioms actual_binder_parse


structure HEnv where
  first : Packed
  second : Packed
  k : Nat := 0
  x : Nat := 0

def HEnv.row (env : HEnv) : Child→Packed
  | .first => env.first
  | .second => env.second

structure Ops where
  range : Packed→Option Nat
  flags : Packed→Option Nat
  parent : Packed→Option Nat
  wider : Packed→Packed→Option Nat
  under : Nat→Option Nat
  supUnder : Nat→Option Nat

def modelOps : Ops :=
  ⟨some ∘ nativeRange,some ∘ nativeFlags,some ∘ nativeSupportForParent,
    fun a b => some (nativeWider a b),some ∘ nativeUnder,some ∘ nativeSupportUnder⟩

def wordRangeSource (p : Packed) : Option Nat := do
  RustWord.num (← executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv p))
def wordFlagsSource (p : Packed) : Option Nat := do
  RustWord.num (← executeMethod .flags .u8 ExactWords.flagsRust (rowEnv p))

theorem word_range_source (p : Packed) : wordRangeSource p=some (nativeRange p) := by
  unfold wordRangeSource
  rw [actual_range_semantics]
  rfl

theorem word_flags_source (p : Packed) : wordFlagsSource p=some (nativeFlags p) := by
  unfold wordFlagsSource
  rw [actual_flags_semantics]
  rfl

def baseOps : Ops := {modelOps with range:=wordRangeSource,flags:=wordFlagsSource}

theorem base_ops_exact : baseOps=modelOps := by
  have hr : wordRangeSource=some ∘ nativeRange := funext word_range_source
  have hf : wordFlagsSource=some ∘ nativeFlags := funext word_flags_source
  unfold baseOps
  rw [hr,hf]
  rfl

def evalH (ops : Ops) (env : HEnv) : HExpr→Option Nat
  | .num n => some n
  | .lbr c => some (env.row c).lbr
  | .sup c => some (env.row c).sup
  | .flags c => ops.flags (env.row c)
  | .range c => ops.range (env.row c)
  | .parent c => ops.parent (env.row c)
  | .wider => ops.wider env.first env.second
  | .k => some env.k
  | .x => some env.x
  | .max a b => do pure (max (← evalH ops env a) (← evalH ops env b))
  | .bor a b => do pure ((← evalH ops env a) ||| (← evalH ops env b))
  | .under a => do ops.under (← evalH ops env a)
  | .supUnder a => do ops.supUnder (← evalH ops env a)
  | .satSub1 a => do pure ((← evalH ops env a)-1)
  | .shr1 a => do pure ((← evalH ops env a) >>> 1)
  | .ifEq a b yes no => do
    if (← evalH ops env a)=(← evalH ops env b) then evalH ops env yes else evalH ops env no
  | .bindK a body => do
    let k ← evalH ops env a
    evalH ops {env with k:=k} body

def executeWider (p q : Packed) : Option Nat := do
  evalH baseOps ⟨p,q,0,0⟩ (← parseWider ExactBuild.widerRust)
def executeParent (p : Packed) : Option Nat := do
  evalH baseOps ⟨p,p,0,0⟩ (← parseMethod .supportParent ExactBuild.parentRust)
def zeroPacked : Packed := ⟨0,0,0⟩
def executeUnder (k : Nat) : Option Nat := do
  evalH baseOps ⟨zeroPacked,zeroPacked,k,0⟩ (← parseMethod .under ExactBuild.underRust)
def executeSupUnder (x : Nat) : Option Nat := do
  evalH baseOps ⟨zeroPacked,zeroPacked,0,x⟩ (← parseMethod .supUnder ExactBuild.supUnderRust)

theorem actual_wider_semantics (p q : Packed) :
    executeWider p q=some (nativeWider p q) := by
  unfold executeWider
  rw [actual_wider_parse,base_ops_exact]
  simp [widerAst,evalH,HEnv.row,modelOps,nativeWider]
  split <;> rfl

theorem actual_parent_semantics (p : Packed) :
    executeParent p=some (nativeSupportForParent p) := by
  unfold executeParent
  rw [actual_parent_parse,base_ops_exact]
  simp [parentAst,evalH,HEnv.row,nativeSupportForParent]
  split <;> rfl

theorem actual_under_semantics (k : Nat) :
    executeUnder k=some (nativeUnder k) := by
  unfold executeUnder
  rw [actual_under_parse,base_ops_exact]
  simp [underAst,evalH,nativeUnder]
  split <;> rfl

theorem actual_sup_under_semantics (x : Nat) :
    executeSupUnder x=some (nativeSupportUnder x) := by
  unfold executeSupUnder
  rw [actual_sup_under_parse,base_ops_exact]
  simp [supUnderAst,evalH,nativeSupportUnder]
  split <;> rfl

/-- Every helper used by the real parsed builder now runs the relevant parsed
source, including parsed range, flags, support and pack from M49. -/
def parsedOps : Ops :=
  ⟨wordRangeSource,wordFlagsSource,executeParent,executeWider,executeUnder,executeSupUnder⟩

theorem parsed_ops_exact : parsedOps=modelOps := by
  have hr : wordRangeSource=some ∘ nativeRange := funext word_range_source
  have hf : wordFlagsSource=some ∘ nativeFlags := funext word_flags_source
  have hp : executeParent=some ∘ nativeSupportForParent := funext actual_parent_semantics
  have hw : executeWider=(fun a b => some (nativeWider a b)) := funext (fun a => funext (actual_wider_semantics a))
  have hu : executeUnder=some ∘ nativeUnder := funext actual_under_semantics
  have hs : executeSupUnder=some ∘ nativeSupportUnder := funext actual_sup_under_semantics
  unfold parsedOps modelOps
  rw [hr,hf,hp,hw,hu,hs]

def executeBuilder (binder : Bool) (src : List Nat) (p q : Packed) : Option Packed := do
  let ast ← parseBuilder binder src
  let env : HEnv := ⟨p,q,0,0⟩
  let flags ← evalH parsedOps env ast.flags
  let range ← evalH parsedOps env ast.range
  let support ← evalH parsedOps env ast.support
  executeMake ExactWords.makeRust false false flags range support

theorem actual_app_semantics (p q : Packed) :
    executeBuilder false ExactBuild.appRust p q=some (nativeMake false false
      (nativeFlags p ||| nativeFlags q) (nativeWider p q)
      (nativeSupportForParent p ||| nativeSupportForParent q)) := by
  unfold executeBuilder
  rw [actual_app_parse,parsed_ops_exact]
  simp [appAst,evalH,HEnv.row,modelOps,actual_make_semantics]

theorem actual_binder_semantics (p q : Packed) :
    executeBuilder true ExactBuild.binderRust p q=some (nativeMake false false
      (nativeFlags p ||| nativeFlags q) (max (nativeRange p) (nativeUnder (nativeRange q)))
      (nativeSupportForParent p ||| nativeSupportUnder (nativeSupportForParent q))) := by
  unfold executeBuilder
  rw [actual_binder_parse,parsed_ops_exact]
  simp [binderAst,evalH,HEnv.row,modelOps,actual_make_semantics]

def strictAssemble : Raw Row→Option Row
  | .app a b => do pure ⟨.app a.tree b.tree, ← executeBuilder false ExactBuild.appRust a.packed b.packed⟩
  | .lam a b => do pure ⟨.lam a.tree b.tree, ← executeBuilder true ExactBuild.binderRust a.packed b.packed⟩
  | .pi a b => do pure ⟨.pi a.tree b.tree, ← executeBuilder true ExactBuild.binderRust a.packed b.packed⟩
  | r => r.assembleParsed

theorem strict_assemble_exact (r : Raw Row) : strictAssemble r=some r.assemble := by
  cases r <;> simp only [strictAssemble,parsed_assemble_exact,actual_app_semantics,actual_binder_semantics,Raw.assemble] <;> rfl

def strictPublish (st : SparseTable Row) (id : Nat) (raw : Raw Nat) : Option (SparseTable Row) := do
  if raw.earlier id then
    let resolved ← raw.mapM (TableLookup st)
    let row ← strictAssemble resolved
    fill st id row
  else none

theorem strict_publish_exact (st : SparseTable Row) (id : Nat) (raw : Raw Nat) :
    strictPublish st id raw=publishSparse st id raw := by
  unfold strictPublish publishSparse
  split
  · cases raw.mapM (TableLookup st)
    · rfl
    · simp [strict_assemble_exact]
  · rfl

def strictReplay (st : SparseTable Row) : List (Nat×Raw Nat)→Option (SparseTable Row)
  | [] => some st
  | (id,raw)::rest => do strictReplay (← strictPublish st id raw) rest

theorem strict_replay_exact (st : SparseTable Row) (steps : List (Nat×Raw Nat)) :
    strictReplay st steps=sparseReplay st steps := by
  induction steps generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,r⟩
    simp only [strictReplay,sparseReplay,strict_publish_exact]
    cases publishSparse st i r
    · rfl
    · exact ih _

theorem strict_source_closed (n : Nat) (final : SparseTable Row) (steps : List (Nat×Raw Nat))
    (h : strictReplay (List.replicate n none) steps=some final) (id : Nat) (row : Row)
    (hr : TableLookup final id=some row)
    (accepted : RustClosed.executeClosed ExactClosed.checkRust true (some row.packed)=some true) :
    ScopedAt row.tree 0 ∧ contains row.tree .fvar=false ∧
      contains row.tree .exprMVar=false ∧ contains row.tree .levelMVar=false := by
  rw [strict_replay_exact] at h
  have hv := table_lookup_valid final _ (sparse_replay_established n final steps h) id row hr
  unfold Row.Valid at hv
  rw [hv] at accepted
  exact RustClosed.source_closed_accept_semantic row.tree accepted

#print axioms actual_wider_semantics
#print axioms actual_parent_semantics
#print axioms actual_under_semantics
#print axioms actual_sup_under_semantics
#print axioms parsed_ops_exact
#print axioms actual_app_semantics
#print axioms actual_binder_semantics
#print axioms strict_replay_exact
#print axioms strict_source_closed
end RustBuild
