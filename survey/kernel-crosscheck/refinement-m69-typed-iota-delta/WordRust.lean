import Lean
import Metadata
import ExactWords
namespace RustWord
open SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

inductive Tok where
  | fnK | selfK | kind | exprKind | letVariant | extra | boolK | u8 | u16 | u32 | a | b | flags | lbr | sup
  | exprNode | bits | letK | ifK | elseK | fromK | minK | asK | maxK
  | lbrLarge | largeRange | supportNoneK | supportMaxRange | bitsExtra | hasOwn | hasFvar | hasExprMvar | hasLevelMvar
  | looseRange | hasFvarFn | hasMvarFn | makeFn | zero | maskF
  | lp | rp | lb | rb | comma | colon | semi | dot | gt | lt | eq | bar | amp | bang | minus
deriving DecidableEq, Repr

def word : List Nat→Option Tok
  | [102, 110] => some .fnK
  | [115, 101, 108, 102] => some .selfK
  | [107, 105, 110, 100] => some .kind
  | [69, 120, 112, 114, 75, 105, 110, 100] => some .exprKind
  | [76, 101, 116] => some .letVariant
  | [101, 120, 116, 114, 97] => some .extra
  | [98, 111, 111, 108] => some .boolK
  | [117, 56] => some .u8
  | [117, 49, 54] => some .u16
  | [117, 51, 50] => some .u32
  | [97] => some .a
  | [98] => some .b
  | [102, 108, 97, 103, 115] => some .flags
  | [108, 98, 114] => some .lbr
  | [115, 117, 112] => some .sup
  | [69, 120, 112, 114, 78, 111, 100, 101] => some .exprNode
  | [98, 105, 116, 115] => some .bits
  | [108, 101, 116] => some .letK
  | [105, 102] => some .ifK
  | [101, 108, 115, 101] => some .elseK
  | [102, 114, 111, 109] => some .fromK
  | [109, 105, 110] => some .minK
  | [97, 115] => some .asK
  | [77, 65, 88] => some .maxK
  | [76, 66, 82, 95, 76, 65, 82, 71, 69] => some .lbrLarge
  | [76, 65, 82, 71, 69, 95, 82, 65, 78, 71, 69] => some .largeRange
  | [83, 85, 80, 80, 79, 82, 84, 95, 78, 79, 78, 69] => some .supportNoneK
  | [83, 85, 80, 80, 79, 82, 84, 95, 77, 65, 88, 95, 82, 65, 78, 71, 69] => some .supportMaxRange
  | [66, 73, 84, 83, 95, 69, 88, 84, 82, 65] => some .bitsExtra
  | [72, 65, 83, 95, 79, 87, 78, 95, 70, 86, 65, 82] => some .hasOwn
  | [72, 65, 83, 95, 70, 86, 65, 82] => some .hasFvar
  | [72, 65, 83, 95, 69, 88, 80, 82, 95, 77, 86, 65, 82] => some .hasExprMvar
  | [72, 65, 83, 95, 76, 69, 86, 69, 76, 95, 77, 86, 65, 82] => some .hasLevelMvar
  | [108, 111, 111, 115, 101, 95, 98, 118, 97, 114, 95, 114, 97, 110, 103, 101] => some .looseRange
  | [104, 97, 115, 95, 102, 118, 97, 114] => some .hasFvarFn
  | [104, 97, 115, 95, 109, 118, 97, 114] => some .hasMvarFn
  | [109, 97, 107, 101] => some .makeFn
  | [48] => some .zero
  | [48, 120, 70] => some .maskF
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
  | 33 => some .bang
  | 45 => some .minus
  | _ => none

def isWord (x : Nat) : Bool :=
  decide (65≤x ∧ x≤90) || decide (97≤x ∧ x≤122) || decide (48≤x ∧ x≤57) || decide (x=95)
def isSpace (x : Nat) : Bool := x==32 || x==10 || x==13 || x==9
def flush (pending : List Nat) (rev : List Tok) : Option (List Tok) :=
  match pending with
  | [] => some rev
  | _ => do pure ((← word pending.reverse)::rev)

/-- The selected source uses line comments only. Rejects other slash forms. -/
def lexAux : List Nat→List Nat→List Tok→Bool→Option (List Tok)
  | [],pending,rev,_ => do pure (← flush pending rev).reverse
  | c::cs,pending,rev,true =>
    if c=10 then lexAux cs pending rev false else lexAux cs pending rev true
  | 47::47::cs,pending,rev,false => do lexAux cs [] (← flush pending rev) true
  | c::cs,pending,rev,false =>
    if isWord c then lexAux cs (c::pending) rev false
    else if isSpace c then do lexAux cs [] (← flush pending rev) false
    else do lexAux cs [] ((← punct c)::(← flush pending rev)) false

def lex (src : List Nat) : Option (List Tok) := lexAux src [] [] false

inductive Ref where | kind | extra | flags | lbr | sup | bits | flagResult
deriving DecidableEq, Repr
inductive Expr where
  | num (n : Nat)
  | bool (b : Bool)
  | ref (r : Ref)
  | widen32 (a : Expr)
  | cast16 (a : Expr)
  | min (a b : Expr)
  | bor (a b : Expr)
  | band (a b : Expr)
  | not32 (a : Expr)
  | eq (a b : Expr)
  | ne (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | ge (a b : Expr)
  | ite (c a b : Expr)
deriving DecidableEq, Repr

def constants : Tok→Option Expr
  | .zero => some (.num 0)
  | .maskF => some (.num 15)
  | .lbrLarge => some (.num lbrLarge)
  | .largeRange => some (.num halfWord)
  | .supportNoneK => some (.num wordMax)
  | .supportMaxRange => some (.num supportMax)
  | .bitsExtra => some (.num 16)
  | .hasOwn => some (.num 32)
  | .hasFvar => some (.num 1)
  | .hasExprMvar => some (.num 2)
  | .hasLevelMvar => some (.num 4)
  | .kind => some (.ref .kind)
  | .extra => some (.ref .extra)
  | .flags => some (.ref .flags)
  | .lbr => some (.ref .lbr)
  | .sup => some (.ref .sup)
  | _ => none

mutual
def parsePrimary : Nat→List Tok→Option (Expr×List Tok)
  | 0,_ => none
  | n+1,.ifK::ts => do
    let (c,ts) ← parseExpr n ts
    let .lb::ts := ts | none
    let (a,ts) ← parseExpr n ts
    let .rb::.elseK::ts := ts | none
    let (b,ts) ← match ts with
      | .lb::tail => do
        let (b,tail) ← parseExpr n tail
        let .rb::rest := tail | none
        some (b,rest)
      | _ => parsePrimary n ts
    some (.ite c a b,ts)
  | n+1,.lp::ts => do
    let (e,ts) ← parseExpr n ts
    let .rp::ts := ts | none
    some (e,ts)
  | n+1,.bang::ts => do
    let (e,ts) ← parsePrimary n ts
    some (.not32 e,ts)
  | n+1,.u32::.colon::.colon::.fromK::.lp::ts => do
    let (e,ts) ← parseExpr n ts
    let .rp::ts := ts | none
    some (.widen32 e,ts)
  | _+1,.lbr::.dot::.minK::.lp::.u32::.colon::.colon::.fromK::.lp::.lbrLarge::.rp::.rp::.asK::.u16::ts =>
    some (.cast16 (.min (.ref .lbr) (.widen32 (.num lbrLarge))),ts)
  | _+1,.u32::.colon::.colon::.maxK::ts => some (.num wordMax,ts)
  | _+1,.exprKind::.colon::.colon::.letVariant::ts => some (.bool true,ts)
  | _+1,.selfK::.dot::.flags::.lp::.rp::ts => some (.ref .flagResult,ts)
  | _+1,.selfK::.dot::.lbr::ts => some (.ref .lbr,ts)
  | _+1,.selfK::.dot::.sup::ts => some (.ref .sup,ts)
  | _+1,.selfK::.dot::.bits::ts => some (.ref .bits,ts)
  | _+1,t::ts => do pure ((← constants t),ts)
  | _,_ => none
def parseBit : Nat→List Tok→Option (Expr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parsePrimary n ts
    match ts with
    | .bar::tail => do
      let (b,tail) ← parsePrimary n tail
      some (.bor a b,tail)
    | .amp::tail => do
      let (b,tail) ← parsePrimary n tail
      some (.band a b,tail)
    | _ => some (a,ts)
def parseExpr : Nat→List Tok→Option (Expr×List Tok)
  | 0,_ => none
  | n+1,ts => do
    let (a,ts) ← parseBit n ts
    match ts with
    | .eq::.eq::tail => do
      let (b,tail) ← parseBit n tail
      some (.eq a b,tail)
    | .bang::.eq::tail => do
      let (b,tail) ← parseBit n tail
      some (.ne a b,tail)
    | .gt::.eq::tail => do
      let (b,tail) ← parseBit n tail
      some (.ge a b,tail)
    | .lt::.eq::tail => do
      let (b,tail) ← parseBit n tail
      some (.le a b,tail)
    | .lt::tail => do
      let (b,tail) ← parseBit n tail
      some (.lt a b,tail)
    | _ => some (a,ts)
end

structure MakeAst where
  support : Expr
  bits : Expr
  range : Expr
deriving DecidableEq, Repr

def parseMakeTokens (ts : List Tok) : Option MakeAst := do
  let .fnK::.makeFn::.lp::.kind::.colon::.exprKind::.comma::.extra::.colon::.boolK::.comma::
      .a::.colon::.u32::.comma::.b::.colon::.u32::.comma::.flags::.colon::.u8::.comma::
      .lbr::.colon::.u32::.comma::.sup::.colon::.u32::.comma::.rp::.minus::.gt::.exprNode::.lb::
      .letK::.sup::.eq::ts := ts | none
  let (s,ts) ← parseExpr ts.length ts
  let .semi::.exprNode::.lb::.kind::.comma::.bits::.colon::ts := ts | none
  let (bits,ts) ← parseExpr ts.length ts
  let .comma::.lbr::.colon::ts := ts | none
  let (lbr,ts) ← parseExpr ts.length ts
  if ts=[.comma,.a,.comma,.b,.comma,.sup,.comma,.rb,.rb] then some ⟨s,bits,lbr⟩ else none

def parseMake (src : List Nat) : Option MakeAst := do parseMakeTokens (← lex src)

def parseMethod (name resultType : Tok) (src : List Nat) : Option Expr := do
  let ts ← lex src
  let .fnK::f::.lp::.amp::.selfK::.rp::.minus::.gt::r::.lb::ts := ts | none
  if f=name ∧ r=resultType then
    let (e,ts) ← parseExpr ts.length ts
    if ts=[.rb] then some e else none
  else none

def makeAst : MakeAst :=
  ⟨.ite (.ge (.ref .lbr) (.widen32 (.num lbrLarge)))
    (.ite (.lt (.ref .lbr) (.num halfWord)) (.bor (.num halfWord) (.ref .lbr)) (.num wordMax))
    (.ite (.eq (.ref .kind) (.bool true)) (.num wordMax)
      (.ite (.eq (.ref .lbr) (.num 0)) (.num 0)
        (.ite (.le (.ref .lbr) (.num supportMax)) (.ref .sup) (.num wordMax)))),
    .bor (.ref .flags) (.ite (.ref .extra) (.num 16) (.num 0)),
    .cast16 (.min (.ref .lbr) (.widen32 (.num lbrLarge)))⟩

def rangeAst : Expr :=
  .ite (.ne (.ref .lbr) (.num lbrLarge)) (.widen32 (.ref .lbr))
    (.ite (.ne (.ref .sup) (.num wordMax)) (.band (.ref .sup) (.not32 (.num halfWord))) (.num wordMax))
def flagsAst : Expr := .band (.ref .bits) (.bor (.num 15) (.num 32))
def fvarAst : Expr := .ne (.band (.ref .flagResult) (.num 1)) (.num 0)
def mvarAst : Expr := .ne (.band (.ref .flagResult) (.bor (.num 2) (.num 4))) (.num 0)

theorem actual_make_parse : parseMake ExactWords.makeRust=some makeAst := by rfl
theorem actual_range_parse : parseMethod .looseRange .u32 ExactWords.rangeRust=some rangeAst := by rfl
theorem actual_flags_parse : parseMethod .flags .u8 ExactWords.flagsRust=some flagsAst := by rfl
theorem actual_fvar_parse : parseMethod .hasFvarFn .boolK ExactWords.hasFvarRust=some fvarAst := by rfl
theorem actual_mvar_parse : parseMethod .hasMvarFn .boolK ExactWords.hasMvarRust=some mvarAst := by rfl

#print axioms actual_make_parse
#print axioms actual_range_parse
#print axioms actual_flags_parse
#print axioms actual_fvar_parse
#print axioms actual_mvar_parse


inductive Val where | num (n : Nat) | bool (b : Bool)
deriving DecidableEq, Repr
abbrev Env := Ref→Val

def num (v : Val) : Option Nat :=
  match v with | .num n => some n | _ => none
def bool (v : Val) : Option Bool :=
  match v with | .bool b => some b | _ => none

/-- Arithmetic operational semantics of the restricted grammar. Unsigned
values are mathematical natural representations of native words; OR/AND
preserve widths on valid inputs, widening is identity, u16 cast explicitly
truncates, and ! is the source expression's u32 complement. -/
def eval (env : Env) : Expr→Option Val
  | .num n => some (.num n)
  | .bool b => some (.bool b)
  | .ref x => some (env x)
  | .widen32 a => do pure (.num (← num (← eval env a)))
  | .cast16 a => do pure (.num ((← num (← eval env a)) % 2^16))
  | .min a b => do pure (.num (Nat.min (← num (← eval env a)) (← num (← eval env b))))
  | .bor a b => do pure (.num ((← num (← eval env a)) ||| (← num (← eval env b))))
  | .band a b => do pure (.num ((← num (← eval env a)) &&& (← num (← eval env b))))
  | .not32 a => do pure (.num (wordMax ^^^ (← num (← eval env a))))
  | .eq a b => do pure (.bool (decide ((← eval env a)=(← eval env b))))
  | .ne a b => do pure (.bool (decide ((← eval env a)≠(← eval env b))))
  | .lt a b => do pure (.bool (decide ((← num (← eval env a))<(← num (← eval env b)))))
  | .le a b => do pure (.bool (decide ((← num (← eval env a))≤(← num (← eval env b)))))
  | .ge a b => do pure (.bool (decide ((← num (← eval env a))≥(← num (← eval env b)))))
  | .ite c a b => do
    if (← bool (← eval env c)) then eval env a else eval env b

def makeEnv (isLet extra : Bool) (flags r sup : Nat) : Env
  | .kind => .bool isLet
  | .extra => .bool extra
  | .flags => .num flags
  | .lbr => .num r
  | .sup => .num sup
  | _ => .num 0

def rowEnv (p : Packed) (flagResult : Nat := 0) : Env
  | .bits => .num p.bits
  | .lbr => .num p.lbr
  | .sup => .num p.sup
  | .flagResult => .num flagResult
  | _ => .num 0

def executeMake (src : List Nat) (isLet extra : Bool) (flags r sup : Nat) : Option Packed := do
  let m ← parseMake src
  let env := makeEnv isLet extra flags r sup
  let support ← num (← eval env m.support)
  let bits ← num (← eval env m.bits)
  let lbr ← num (← eval env m.range)
  pure ⟨bits,lbr,support⟩

def executeMethod (name resultType : Tok) (src : List Nat) (env : Env) : Option Val := do
  eval env (← parseMethod name resultType src)

theorem make_support_eval (isLet extra : Bool) (flags r sup : Nat) :
    eval (makeEnv isLet extra flags r sup) makeAst.support =
      some (.num (nativeMake isLet extra flags r sup).sup) := by
  by_cases hz : r=0
  · subst r
    cases isLet <;> simp [makeAst,makeEnv,eval,num,bool,nativeMake,lbrLarge,halfWord,supportNone]
  · by_cases hl : lbrLarge≤r
    · by_cases hh : r<halfWord <;>
        simp [makeAst,makeEnv,eval,num,bool,nativeMake,hl,hh,supportNone]
    · cases isLet
      · by_cases hs : r≤supportMax <;>
          simp [makeAst,makeEnv,eval,num,bool,nativeMake,hl,hz,hs,supportNone]
      · simp [makeAst,makeEnv,eval,num,bool,nativeMake,hl,supportNone]

theorem make_bits_eval (isLet extra : Bool) (flags r sup : Nat) :
    eval (makeEnv isLet extra flags r sup) makeAst.bits =
      some (.num (nativeMake isLet extra flags r sup).bits) := by
  cases extra <;> simp [makeAst,makeEnv,eval,num,bool,nativeMake]

theorem make_range_eval (isLet extra : Bool) (flags r sup : Nat) :
    eval (makeEnv isLet extra flags r sup) makeAst.range =
      some (.num (nativeMake isLet extra flags r sup).lbr) := by
  have hm : min r lbrLarge<2^16 := by have := Nat.min_le_right r lbrLarge; dsimp [lbrLarge] at *;omega
  simp [makeAst,makeEnv,eval,num,nativeMake,Nat.mod_eq_of_lt hm]

theorem actual_make_semantics (isLet extra : Bool) (flags r sup : Nat) :
    executeMake ExactWords.makeRust isLet extra flags r sup=some (nativeMake isLet extra flags r sup) := by
  unfold executeMake
  rw [actual_make_parse]
  change (do
    let support ← num (← eval (makeEnv isLet extra flags r sup) makeAst.support)
    let bits ← num (← eval (makeEnv isLet extra flags r sup) makeAst.bits)
    let lbr ← num (← eval (makeEnv isLet extra flags r sup) makeAst.range)
    pure (⟨bits,lbr,support⟩ : Packed)) = _
  rw [make_support_eval,make_bits_eval,make_range_eval]
  rfl

theorem actual_range_semantics (p : Packed) :
    executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv p)=some (.num (nativeRange p)) := by
  have hnot : wordMax ^^^ halfWord=lowMask := rfl
  unfold executeMethod
  rw [actual_range_parse]
  by_cases hl : p.lbr≠lbrLarge <;> by_cases hs : p.sup≠wordMax <;>
    simp [rangeAst,rowEnv,eval,num,bool,nativeRange,hnot,hl,hs,supportNone]

theorem actual_flags_semantics (p : Packed) :
    executeMethod .flags .u8 ExactWords.flagsRust (rowEnv p)=some (.num (nativeFlags p)) := by
  unfold executeMethod
  rw [actual_flags_parse]
  rfl

def executeFVar (p : Packed) : Option Val := do
  let f ← num (← executeMethod .flags .u8 ExactWords.flagsRust (rowEnv p))
  executeMethod .hasFvarFn .boolK ExactWords.hasFvarRust (rowEnv p f)
def executeMVar (p : Packed) : Option Val := do
  let f ← num (← executeMethod .flags .u8 ExactWords.flagsRust (rowEnv p))
  executeMethod .hasMvarFn .boolK ExactWords.hasMvarRust (rowEnv p f)

theorem actual_fvar_semantics (p : Packed) :
    executeFVar p=some (.bool (nativeHasFVar p)) := by
  unfold executeFVar executeMethod
  rw [actual_flags_parse,actual_fvar_parse]
  change some (Val.bool (decide (Val.num (nativeFlags p &&& 1)≠Val.num 0)))=some (Val.bool (nativeHasFVar p))
  unfold nativeHasFVar
  by_cases h : nativeFlags p &&& 1=0
  · rw [h]; rfl
  · have hn : Val.num (nativeFlags p &&& 1)≠Val.num 0 := fun q => h (Val.num.inj q)
    simp only [decide_eq_true hn,decide_eq_true h]

theorem actual_mvar_semantics (p : Packed) :
    executeMVar p=some (.bool (nativeHasMVar p)) := by
  unfold executeMVar executeMethod
  rw [actual_flags_parse,actual_mvar_parse]
  change some (Val.bool (decide (Val.num (nativeFlags p &&& 6)≠Val.num 0)))=some (Val.bool (nativeHasMVar p))
  unfold nativeHasMVar
  by_cases h : nativeFlags p &&& 6=0
  · rw [h]; rfl
  · have hn : Val.num (nativeFlags p &&& 6)≠Val.num 0 := fun q => h (Val.num.inj q)
    simp only [decide_eq_true hn,decide_eq_true h]

/-- Exact parsed source composition of make and range at the finite native
word widths established in M43. All arbitrary input bit patterns included. -/
theorem actual_source_word_range (isLet extra : Bool) (flags : BitVec 8) (r sup : BitVec 32) :
    (do let row ← executeMake ExactWords.makeRust isLet extra flags.toNat r.toNat sup.toNat
        executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv row)) =
      some (.num (capRange r.toNat)) := by
  rw [actual_make_semantics]
  change executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv (nativeMake isLet extra flags.toNat r.toNat sup.toNat)) = _
  rw [actual_range_semantics,nativeRange_make]

/-- Direct semantic closure for a modeled node built by M43's universal
construction when the exact parsed source flag/range methods report clean.
The actual native store/executable correspondence is still separate. -/
theorem parsed_closure_sound (e : E)
    (mf : executeMVar (build e)=some (.bool false))
    (ff : executeFVar (build e)=some (.bool false))
    (r : executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv (build e))=some (.num 0)) :
    ScopedAt e 0 ∧ contains e .fvar=false ∧ contains e .exprMVar=false ∧ contains e .levelMVar=false := by
  rw [actual_mvar_semantics] at mf
  rw [actual_fvar_semantics] at ff
  rw [actual_range_semantics] at r
  have hm := Val.bool.inj (Option.some.inj mf)
  have hf := Val.bool.inj (Option.some.inj ff)
  have hr := Val.num.inj (Option.some.inj r)
  exact check_closed_sound e ⟨by simp [hm],by simp [hf],hr⟩

#print axioms actual_make_semantics
#print axioms actual_range_semantics
#print axioms actual_flags_semantics
#print axioms actual_fvar_semantics
#print axioms actual_mvar_semantics
#print axioms actual_source_word_range
#print axioms parsed_closure_sound


theorem parsed_make_word_refines (isLet extra : Bool) (flags : BitVec 8) (r sup : BitVec 32) :
    executeMake ExactWords.makeRust isLet extra flags.toNat r.toNat sup.toNat =
      some ((wordMake isLet extra flags r sup).observe) := by
  rw [actual_make_semantics,word_make_refines]

theorem parsed_range_word_refines (w : WordPacked) :
    executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv w.observe) =
      some (.num (wordRange w).toNat) := by
  rw [actual_range_semantics,word_range_refines]

def mutateFirstOr : List Nat→List Nat
  | 124::rest => 38::rest
  | x::xs => x::mutateFirstOr xs
  | [] => []
example : (executeMake ExactWords.makeRust false false 0 65535 0).map Packed.sup = some 2147549183 := by rfl
example : (executeMake (mutateFirstOr ExactWords.makeRust) false false 0 65535 0).map Packed.sup = some 0 := by rfl

#print axioms parsed_make_word_refines
#print axioms parsed_range_word_refines
end RustWord
