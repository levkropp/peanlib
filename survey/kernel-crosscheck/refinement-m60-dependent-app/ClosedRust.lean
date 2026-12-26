import WordRust
import ExactClosed
namespace RustClosed
open SleanMetadata RustWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

inductive Tok where
  | fnK | checkK | selfK | n | e | nameId | exprId | resultK | ifK | noneK | returnK | rejectK | formatK
  | nameStr | letK | node | ex | hasMvar | hasFvar | rejectAs | rejection | closed | detail | declMvar | declFvar
  | rangeK | superK | termsK | looseBvars | okK | zero | text
  | lp | rp | lb | rb | comma | colon | semi | dot | gt | lt | eq | amp | bang | minus
deriving DecidableEq, Repr
def word : List Nat→Option Tok
  | [102, 110] => some .fnK
  | [99, 104, 101, 99, 107, 95, 99, 108, 111, 115, 101, 100] => some .checkK
  | [115, 101, 108, 102] => some .selfK
  | [110] => some .n
  | [101] => some .e
  | [78, 97, 109, 101, 73, 100] => some .nameId
  | [69, 120, 112, 114, 73, 100] => some .exprId
  | [82] => some .resultK
  | [105, 102] => some .ifK
  | [78, 79, 78, 69] => some .noneK
  | [114, 101, 116, 117, 114, 110] => some .returnK
  | [114, 101, 106, 101, 99, 116] => some .rejectK
  | [102, 111, 114, 109, 97, 116] => some .formatK
  | [110, 97, 109, 101, 95, 115, 116, 114] => some .nameStr
  | [108, 101, 116] => some .letK
  | [110, 111, 100, 101] => some .node
  | [101, 120] => some .ex
  | [104, 97, 115, 95, 109, 118, 97, 114] => some .hasMvar
  | [104, 97, 115, 95, 102, 118, 97, 114] => some .hasFvar
  | [114, 101, 106, 101, 99, 116, 95, 97, 115] => some .rejectAs
  | [82, 101, 106, 101, 99, 116, 105, 111, 110] => some .rejection
  | [99, 108, 111, 115, 101, 100] => some .closed
  | [68, 101, 116, 97, 105, 108] => some .detail
  | [68, 101, 99, 108, 72, 97, 115, 77, 86, 97, 114, 115] => some .declMvar
  | [68, 101, 99, 108, 72, 97, 115, 70, 86, 97, 114, 115] => some .declFvar
  | [108, 111, 111, 115, 101, 95, 98, 118, 97, 114, 95, 114, 97, 110, 103, 101] => some .rangeK
  | [115, 117, 112, 101, 114] => some .superK
  | [116, 101, 114, 109, 115] => some .termsK
  | [76, 79, 79, 83, 69, 95, 66, 86, 65, 82, 83] => some .looseBvars
  | [79, 107] => some .okK
  | [48] => some .zero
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
  | 38 => some .amp
  | 33 => some .bang
  | 45 => some .minus
  | _ => none

inductive Mode where | code | comment | string
deriving DecidableEq
def flush (pending : List Nat) (rev : List Tok) : Option (List Tok) :=
  match pending with
  | [] => some rev
  | _ => do pure ((← word pending.reverse)::rev)

/-- Source diagnostics' string payload is opaque, but only the exact actual
reject call shapes are accepted below. Unsupported escaped strings reject. -/
def lexAux : List Nat→List Nat→List Tok→Mode→Option (List Tok)
  | [],pending,rev,.code => do pure (← flush pending rev).reverse
  | [],_,_,_ => none
  | c::cs,pending,rev,.comment =>
    if c=10 then lexAux cs pending rev .code else lexAux cs pending rev .comment
  | c::cs,pending,rev,.string =>
    if c=34 then lexAux cs pending (.text::rev) .code
    else if c=92 then none else lexAux cs pending rev .string
  | 47::47::cs,pending,rev,.code => do lexAux cs [] (← flush pending rev) .comment
  | 34::cs,pending,rev,.code => do lexAux cs [] (← flush pending rev) .string
  | c::cs,pending,rev,.code =>
    if RustWord.isWord c then lexAux cs (c::pending) rev .code
    else if RustWord.isSpace c then do lexAux cs [] (← flush pending rev) .code
    else do lexAux cs [] ((← punct c)::(← flush pending rev)) .code

def lex (src : List Nat) : Option (List Tok) := lexAux src [] [] .code

inductive Guard where | missing | mvar | fvar | positiveRange
deriving DecidableEq, Repr
inductive Command where | rejectIf (g : Guard) | readNode | accept
deriving DecidableEq, Repr

def parseGuard : List Tok→Option (Guard×List Tok)
  | .e::.eq::.eq::.exprId::.colon::.colon::.noneK::ts => some (.missing,ts)
  | .node::.dot::.hasMvar::.lp::.rp::ts => some (.mvar,ts)
  | .node::.dot::.hasFvar::.lp::.rp::ts => some (.fvar,ts)
  | .node::.dot::.rangeK::.lp::.rp::.gt::.zero::ts => some (.positiveRange,ts)
  | _ => none

/-- Validate the exact four supported diagnostics; no arbitrary statement is
skipped. The payload of the one string token does not affect acceptance. -/
def parseReject : List Tok→Option (List Tok)
  | .lb::.returnK::.rejectK::.lp::.formatK::.bang::.lp::.text::.comma::.selfK::.dot::.nameStr::.lp::.n::.rp::.rp::.rp::.semi::.rb::ts => some ts
  | .lb::.returnK::.rejectAs::.lp::.rejection::.colon::.colon::.closed::.lp::.detail::.colon::.colon::.declMvar::.lp::.n::.comma::.e::.rp::.rp::.rp::.semi::.rb::ts => some ts
  | .lb::.returnK::.rejectAs::.lp::.rejection::.colon::.colon::.closed::.lp::.detail::.colon::.colon::.declFvar::.lp::.n::.comma::.e::.rp::.rp::.rp::.semi::.rb::ts => some ts
  | .lb::.returnK::.rejectK::.lp::.superK::.colon::.colon::.termsK::.colon::.colon::.looseBvars::.rp::.semi::.rb::ts => some ts
  | _ => none

def parseBody : Nat→List Tok→Option (List Command)
  | 0,_ => none
  | _+1,[.okK,.lp,.lp,.rp,.rp,.rb] => some [.accept]
  | fuel+1,.ifK::ts => do
    let (g,ts) ← parseGuard ts
    let ts ← parseReject ts
    pure (.rejectIf g::(← parseBody fuel ts))
  | fuel+1,.letK::.node::.eq::.selfK::.dot::.ex::.lp::.e::.rp::.semi::ts => do
    pure (.readNode::(← parseBody fuel ts))
  | _,_ => none

def parseClosed (src : List Nat) : Option (List Command) := do
  let ts ← lex src
  let .fnK::.checkK::.lp::.amp::.selfK::.comma::.n::.colon::.nameId::.comma::.e::.colon::.exprId::.rp::
      .minus::.gt::.resultK::.lt::.lp::.rp::.gt::.lb::ts := ts | none
  parseBody ts.length ts

def closedAst : List Command :=
  [.rejectIf .missing,.readNode,.rejectIf .mvar,.rejectIf .fvar,.rejectIf .positiveRange,.accept]

theorem actual_check_closed_parse : parseClosed ExactClosed.checkRust=some closedAst := by rfl

/-- Accept/reject projection of actual source. A supported return reject or
reject_as is rejection (actual Err constructors inspected/pinned separately);
diagnostic exception formatting is irrelevant to success. No absent row
read can produce a successful result. -/
def evalGuard (present : Bool) (row : Option Packed) : Guard→Option Bool
  | .missing => some (!present)
  | .mvar => do
    let p ← row
    RustWord.bool (← executeMVar p)
  | .fvar => do
    let p ← row
    RustWord.bool (← executeFVar p)
  | .positiveRange => do
    let p ← row
    let r ← RustWord.num (← executeMethod .looseRange .u32 ExactWords.rangeRust (rowEnv p))
    some (decide (0<r))

def executeCommands (present : Bool) (sourceRow : Option Packed) :
    Option Packed→List Command→Option Bool
  | _,[] => none
  | _,.accept::[] => some true
  | _,.accept::_ => none
  | current,.rejectIf g::rest => do
    if (← evalGuard present current g) then some false
    else executeCommands present sourceRow current rest
  | _,.readNode::rest =>
    match sourceRow with
    | none => none
    | some p => executeCommands present sourceRow (some p) rest

def executeClosed (src : List Nat) (present : Bool) (sourceRow : Option Packed) : Option Bool := do
  executeCommands present sourceRow none (← parseClosed src)

theorem absent_rejected (sourceRow : Option Packed) :
    executeClosed ExactClosed.checkRust false sourceRow=some false := by
  rw [show executeClosed ExactClosed.checkRust false sourceRow =
    executeCommands false sourceRow none closedAst by simp [executeClosed,actual_check_closed_parse]]
  rfl

theorem present_no_row_rejected :
    executeClosed ExactClosed.checkRust true none=none := by
  simp [executeClosed,actual_check_closed_parse,closedAst,executeCommands,evalGuard]

theorem actual_closed_accept_iff (p : Packed) :
    executeClosed ExactClosed.checkRust true (some p)=some true ↔ checkerClosed p := by
  simp [executeClosed,actual_check_closed_parse,closedAst,executeCommands,evalGuard,
    actual_mvar_semantics,actual_fvar_semantics,actual_range_semantics,
    RustWord.num,RustWord.bool,checkerClosed]
  cases nativeHasMVar p <;> cases nativeHasFVar p <;> simp <;> omega

theorem source_closed_accept_semantic (e : E)
    (ok : executeClosed ExactClosed.checkRust true (some (build e))=some true) :
    ScopedAt e 0 ∧ contains e .fvar=false ∧ contains e .exprMVar=false ∧ contains e .levelMVar=false :=
  check_closed_sound e ((actual_closed_accept_iff _).mp ok)

theorem source_closed_word_sound (present : Bool) (w : WordPacked) (e : E)
    (readback : ReadbackAgreement w e)
    (ok : executeClosed ExactClosed.checkRust present (some w.observe)=some true) :
    present=true ∧ ScopedAt e 0 ∧ contains e .fvar=false ∧ contains e .exprMVar=false ∧ contains e .levelMVar=false := by
  cases present with
  | false =>
    rw [absent_rejected] at ok
    cases ok
  | true =>
    have hc := (actual_closed_accept_iff _).mp ok
    rcases hc with ⟨hm,hf,hr⟩
    unfold nativeHasMVar at hm
    unfold nativeHasFVar at hf
    rw [readback.1] at hm hf
    rw [readback.2] at hr
    exact ⟨rfl,check_closed_sound _ ⟨hm,hf,hr⟩⟩

#print axioms actual_check_closed_parse
#print axioms absent_rejected
#print axioms present_no_row_rejected
#print axioms actual_closed_accept_iff
#print axioms source_closed_accept_semantic
#print axioms source_closed_word_sound


def mutateMvarGuard : List Nat→List Nat
  | 104::97::115::95::109::118::97::114::rest => 104::97::115::95::102::118::97::114::rest
  | x::xs => x::mutateMvarGuard xs
  | [] => []
example : executeClosed ExactClosed.checkRust true (some ⟨2,0,0⟩)=some false := by rfl
example : executeClosed (mutateMvarGuard ExactClosed.checkRust) true (some ⟨2,0,0⟩)=some true := by rfl
end RustClosed
