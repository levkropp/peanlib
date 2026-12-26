import SourceTrace
open Lean4Lean CompactDependent NativeTyping DependentFrames SourceTrace
namespace DeclarationGate

/-- Exact original serialized ExprID -> contextual native V ID denotation.
Constructed from an independently checked evaluator/readback witness; this
does not authorize an arbitrary source extractor to claim equality. -/
structure SourceRead (o:Obs) where
  exprId : Nat
  valId : Nat
  ctx : Nat
  source : RExpr
  exact : o.values ctx valId=some (erase source)

/-- Closed nonbinding M29 evaluator witness, with exact identity universe
substitution and independently bound source/target value observations. -/
def fromEval (o:Obs) (ev:NativeEval.Obs) (w:EvalMachine.Checked ev)
    (ctx:Nat) (term:NativeEval.Expr) (v:RExpr)
    (ht:ev.terms w.entry.key.expr=some term)
    (hs:ev.levels w.entry.key.sub=some (VLevel.params o.U))
    (hv:ev.values w.entry.val=some v)
    (bound:o.values ctx w.entry.val=some (erase v))
    (wf:(erase (NativeEval.toR term)).LevelWF o.U) : SourceRead o :=
  ⟨w.entry.key.expr,w.entry.val,ctx,NativeEval.toR term,by
    have h:=EvalMachine.checked_sound ev w ht hs hv
    rw [VExpr.LevelWF.instL_id wf] at h
    simpa [h] using bound⟩

/-- Ordinary closed Lam/Pi M30 source witness: exact empty logical input
environment and identity levels; no unread substitution can affect a
source term whose free-variable support has independently been checked. -/
def fromClosure (o:Obs) (ev:ClosureMachine.Obs) (w:ClosureMachine.Checked ev)
    (bound:o.values w.key.ctx w.out=some (erase w.view))
    (_empty:w.key.env=0)
    (_slots:w.orig=[])
    (closed:ClosureTrim.need w.term=[])
    (levels:w.levels=VLevel.params o.U)
    (wf:(erase w.term).LevelWF o.U) : SourceRead o :=
  ⟨w.key.expr,w.out,w.key.ctx,w.term,by
    have h:=w.semantic
    rw [levels,VExpr.LevelWF.instL_id wf] at h
    rw [ClosureTrim.closed_empty_semantic w.term _ closed] at h
    simpa [h] using bound⟩

/-- Actual declaration header/value frame fields from independent source
target binding (structured name, exact source Expr IDs and evaluated V IDs).
The two SourceRead witnesses must refer to these exact raw identities. -/
structure NativeDecl where
  name : Name
  scope : Nat
  typeExpr : Nat
  valueExpr : Nat
  typeVal : Nat
  valueVal : Nat
  typeSort : Nat
  inferred : Nat
  headerRef : Nat
  valueRef : Nat
  finalRef : Option Nat
  eqRank : VLevel

structure Accepted (o:Obs) (authorized:Name) where
  decl : NativeDecl
  expected : SourceRead o
  value : SourceRead o
  nameExact : decl.name=authorized
  sourceExact : expected.exprId=decl.typeExpr ∧ value.exprId=decl.valueExpr ∧
    expected.valId=decl.typeVal ∧ value.valId=decl.valueVal ∧
    expected.ctx=decl.scope ∧ value.ctx=decl.scope
  emptyScope : readCtx o decl.scope=some ⟨[],[]⟩
  header : o.env.HasType o.U [] (erase expected.source) (.sort .zero)
  proof : o.env.HasType o.U [] (erase value.source) (erase expected.source)

/-- Source check_header/check_value for a theorem. Header must check as a
proposition (possibly a semantically equivalent level zero). The final
native exact-value-ID shortcut is permitted only when the independently
observed type is exactly the expected expression. Otherwise use an exact
prior typed E conversion at a sort carrier. -/
def checkDecl (o:Obs) (authorized:Name) (d:NativeDecl) (p:Array (Checked o))
    (expected value:SourceRead o) : Option (Accepted o authorized) := do
  let g:Context:=⟨[],[]⟩
  if hn:d.name=authorized then
    if hx:expected.exprId=d.typeExpr ∧ value.exprId=d.valueExpr ∧
          expected.valId=d.typeVal ∧ value.valId=d.valueVal ∧
          expected.ctx=d.scope ∧ value.ctx=d.scope then
      if hg:readCtx o d.scope=some g then
        match o.values d.scope d.typeSort with
        | some (.sort l)=>
          if hl:l.WF o.U ∧ levelEq l .zero=true then
            let h←take o p d.headerRef (.T d.scope d.typeVal d.typeSort)
              (.ty g (erase expected.source) (.sort l))
            let hprop : o.env.HasType o.U [] (erase expected.source) (.sort .zero) :=
              .defeqDF (.sortDF hl.1 trivial (levelEq_sound hl.2)) h.down
            let inferred←o.values d.scope d.inferred
            let hv←take o p d.valueRef (.T d.scope d.valueVal d.inferred)
              (.ty g (erase value.source) inferred)
            if hi:d.inferred=d.typeVal then
              if he:inferred=erase expected.source then
                return ⟨d,expected,value,hn,hx,hg,hprop,he ▸ hv.down⟩
              else none
            else
              match d.finalRef with
              | none=>none
              | some ix=>
                let he←take o p ix (.E d.scope d.inferred d.typeVal (.sort d.eqRank))
                  (.eq g inferred (erase expected.source) (.sort d.eqRank))
                return ⟨d,expected,value,hn,hx,hg,hprop,.defeqDF he.down hv.down⟩
          else none
        | _=>none
      else none
    else none
  else none

/-- Apply source declaration acceptance to previously admitted source
T/A/E/C frames, rather than an unchecked native success boolean. -/
def checkReplayed (o:Obs) (authorized:Name) (d:NativeDecl)
    (plans:List SourceTrace.Plan) (t:SourceTrace.Tail o plans)
    (expected value:SourceRead o) : Option (Accepted o authorized) :=
  checkDecl o authorized d (t.frames.map Verified.judgment).toArray expected value

theorem accepted_sound (o:Obs) (authorized:Name) (a:Accepted o authorized) :
    a.decl.name=authorized ∧
    a.expected.exprId=a.decl.typeExpr ∧ a.value.exprId=a.decl.valueExpr ∧
    o.env.HasType o.U [] (erase a.expected.source) (.sort .zero) ∧
    o.env.HasType o.U [] (erase a.value.source) (erase a.expected.source) :=
  ⟨a.nameExact,a.sourceExact.1,a.sourceExact.2.1,a.header,a.proof⟩

#print axioms fromEval
#print axioms fromClosure
#print axioms checkDecl
#print axioms checkReplayed
#print axioms accepted_sound
end DeclarationGate