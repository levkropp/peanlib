import ClosedTraceSource
open Lean Elab Command StockSource WholeSource
namespace ClosedTraceVerifier

def readback (d:Data) : Option ClosedEdges.Bound := do
 let ts←decodeSource [] d.terms
 let es←EnvArena.decode d.envs #[]
 let vs←decodeValues ts (d.envs.map EnvArena.Row.rawId) es d.subs [] d.values
 return ⟨ts,es,vs⟩

structure Typed where
 valueId : Nat
 typeId : Nat
 proofName : Name

structure Equality where
 leftId : Nat
 rightId : Nat
 edge : ClosedEdges.Edge

structure Receipt where
 f : Frame
 proofs : List Name

structure State where
 prior : List Receipt := []
 types : List Typed := []
 equals : List Equality := []
 cacheTypeHits : Nat := 0
 cacheEqHits : Nat := 0

def lookupFrame (p:List Receipt) (id:Nat) : Option Receipt := p.find? (fun q=>q.f.id==id)


/-- Cache keys alone are insufficient: require readback of an actual
independently stock checked theorem of the exact expected proposition,
closed universe list and no axioms. Reuse cannot fabricate a receipt. -/
def validateTheorem (n:Name) (A l r:Expr) : CommandElabM Unit := do
 let e←getEnv
 let some (.thmInfo th):=e.find? n | throwError "cache receipt theorem missing"
 let head:=th.type.getAppFn
 let args:=th.type.getAppArgs
 match head with
 | .const eq [_] =>
   unless eq==`Eq && th.levelParams.isEmpty && args==#[A,l,r] do throwError "cache receipt exact proposition mismatch"
 | _=>throwError "cache receipt is not exact equality theorem"
 unless (←collectAxioms n).isEmpty do throwError "cache receipt axiom dependency"

def validateTyped (b:ClosedEdges.Bound) (q:Typed) : CommandElabM Unit := do
 let x←ClosedEdges.readVal b q.valueId
 let A←ClosedEdges.readVal b q.typeId
 validateTheorem q.proofName A x x

def validateEquality (b:ClosedEdges.Bound) (q:Equality) : CommandElabM Unit := do
 let x←ClosedEdges.readVal b q.leftId
 let y←ClosedEdges.readVal b q.rightId
 unless x==q.edge.l && y==q.edge.r do throwError "cache raw-value binding mismatch"
 validateTheorem q.edge.n q.edge.A x y

/-- Independently stock kernel-check exact native T or A typing as a
reflexive equality whose explicit carrier is the asserted *native type*.
No trust in native inferred type or source boolean. -/
def certifyType (cfg:Authority) (b:ClosedEdges.Bound) (st:State) (v t:Nat) :
    CommandElabM (Typed×State) := do
 match st.types.find? (fun q=>q.valueId==v && q.typeId==t) with
 | some q=>do validateTyped b q; return (q,{st with cacheTypeHits:=st.cacheTypeHits+1})
 | none=>
   let x←ClosedEdges.readVal b v
   let A←ClosedEdges.readVal b t
   let u←ClosedEdges.sortLevel A
   let name:=Name.str cfg.witnessPrefix s!"type_{v}_{t}"
   let ty:=mkAppN (.const `Eq [u]) #[A,x,x]
   let pr:=mkAppN (.const `Eq.refl [u]) #[A,x]
   liftCoreM <| addDecl (.thmDecl {name,levelParams:=[],type:=ty,value:=pr})
   unless (←collectAxioms name).isEmpty do throwError "typed receipt axioms {name}"
   let q:Typed:=⟨v,t,name⟩
   return (q,{st with types:=q::st.types})

/-- Exact raw pair proof sharing; if native pair occurs reversed, build
actual typed Eq.symm from earlier independently kernel-checked edge. -/
def certifyEq (cfg:Authority) (b:ClosedEdges.Bound) (st:State) (l r:Nat) :
    CommandElabM (Equality×State) := do
 match st.equals.find? (fun q=>q.leftId==l && q.rightId==r) with
 | some q=>do validateEquality b q; return (q,{st with cacheEqHits:=st.cacheEqHits+1})
 | none=>
   let label:=s!"whole_eq_{l}_{r}"
   let edge←match st.equals.find? (fun q=>q.leftId==r && q.rightId==l) with
     | some q=>do validateEquality b q; ClosedEdges.symEdge cfg.witnessPrefix label q.edge
     | none=>ClosedEdges.declareEdge cfg.witnessPrefix label (←ClosedEdges.readVal b l) (←ClosedEdges.readVal b r)
   let q:Equality:=⟨l,r,edge⟩
   return (q,{st with equals:=q::st.equals})

/-- Closed positive operands can be weakened into a verified active local
context. Arbitrary open success is unsupported and rejected. Failed native
E/C probes carry no equality witness and can never be used as a success. -/
def failed (f:Frame) : Bool :=
 (f.mode==.E || f.mode==.C) && f.result==0

def validateScope (data:Data) (b:ClosedEdges.Bound) (f:Frame) : CommandElabM Unit := do
 let ids←ClosedEdges.require ((data.contexts.find? (fun q=>q.1==f.scope)).map Prod.snd) "exact source scope"
 unless ids==f.locals.map Prod.fst && ids.Nodup do throwError "source scope raw local identities mismatch"
 if f.scope==0 then
   unless ids.isEmpty do throwError "nonempty source root context"
 else
   for (_,t) in f.locals do
     let A←ClosedEdges.readVal b t
     let _←ClosedEdges.sortLevel A
   unless failed f || (f.mode==.E && f.marker=="identity" && f.left==f.right) do
     throwError "unsupported genuinely open successful source frame"
def assertShape (st:State) (f:Frame) : CommandElabM Unit := do
 if (lookupFrame st.prior f.id).isSome then throwError "duplicate source frame {f.id}"
 let cs←f.children.mapM (fun i=>ClosedEdges.require (lookupFrame st.prior i) s!"prior child {i}")
 unless cs.all (fun q=>q.f.parent==f.id) do throwError "source child parent mismatch {f.id}"
 if failed f then
   unless f.marker=="failed_probe" do throwError "unrecognized discarded probe"
   return ()
 match f.mode with
 | .T =>
   unless f.marker=="type-node" || f.marker=="type-cache" do throwError "source T branch marker {f.id}"
 | .A =>
   unless f.marker=="argument" && f.result==1 do throwError "raw argument verdict"
   let c←ClosedEdges.require cs[0]? "argument type child"
   unless c.f.mode==.T && c.f.left==f.left && c.f.result==f.actualType do throwError "argument T child mismatch"
   if f.actualType==f.right then
     unless cs.length==1 do throwError "identity-domain extra children"
   else
     let e←ClosedEdges.require cs[1]? "argument conversion child"
     unless cs.length==2 && e.f.mode==.E && e.f.result==1 && e.f.left==f.actualType && e.f.right==f.right do throwError "argument E child mismatch"
 | .E =>
   unless f.result==1 do throwError "raw equality verdict"
   if f.marker=="identity" then
     unless f.left==f.right && cs.isEmpty && f.memo.isNone do throwError "E identity mismatch"
   else if f.marker=="memo" then
     let m←ClosedEdges.require f.memo "prior memo source"
     let p←ClosedEdges.require (lookupFrame st.prior m) "prior successful equality source"
     unless cs.isEmpty && p.f.mode==.E && p.f.result==1 && ((p.f.left==f.left && p.f.right==f.right) || (p.f.left==f.right && p.f.right==f.left)) do
       throwError "memo pair identity mismatch"
   else if f.marker=="core" then
     let c←ClosedEdges.require cs[0]? "conversion core child"
     unless cs.length==1 && c.f.mode==.C && c.f.result==1 && c.f.left==f.left && c.f.right==f.right do throwError "E core pair mismatch"
   else throwError "unsupported E source branch"
 | .C =>
   unless f.result==1 && ["app","lazy","reduce","quick","proj"].contains f.marker do throwError "unsupported actual C source branch"

/-- Execute every exact closed observed frame independently of the native
verdict. Runtime T/A/C/E identity and earlier source child/memo links are
verified before stock proof publication, then only a typed proof is reused. -/
def step (cfg:Authority) (data:Data) (b:ClosedEdges.Bound) (st:State) (f:Frame) :
    CommandElabM State := do
 validateScope data b f
 assertShape st f
 if failed f then return {st with prior:=⟨f,[]⟩::st.prior}
 match f.mode with
 | .T =>
   let (q,s)←certifyType cfg b st f.left f.result
   return {s with prior:=⟨f,[q.proofName]⟩::s.prior}
 | .A =>
   let (p,s)←certifyType cfg b st f.left f.actualType
   let (q,s)←certifyType cfg b s f.left f.right
   return {s with prior:=⟨f,[p.proofName,q.proofName]⟩::s.prior}
 | .E | .C =>
   let (q,s)←certifyEq cfg b st f.left f.right
   return {s with prior:=⟨f,[q.edge.n]⟩::s.prior}

/-- Bind the exact native header and value roots and original authenticated
source expression IDs to the independently authorized target-only statement
and final typed witnesses. Publish the exact original proof bytes for the first time in this environment
under a distinct name (never use original theorem as proof of new theorem). -/
def finish (cfg:Authority) (data:Data) (b:ClosedEdges.Bound) (st:State) (d:Target) : CommandElabM Unit := do
 unless d.name==cfg.targetName do throwError "wrong exact structured target"
 unless st.prior.length==data.frames.length do throwError "incomplete source frame trace"
 unless st.prior.reverse.map Receipt.f==data.frames do
   throwError "exact source postorder frame identity mismatch"
 for p in st.prior do
   if failed p.f then
     unless p.proofs.isEmpty do throwError "failed probe fabricated a proof"
     continue
   match p.f.mode with
   | .T =>
     let q←ClosedEdges.require (st.types.find? (fun q=>q.valueId==p.f.left && q.typeId==p.f.result)) "final T proof"
     unless p.proofs==[q.proofName] do throwError "T receipt name mismatch"
     validateTyped b q
   | .A =>
     let q←ClosedEdges.require (st.types.find? (fun q=>q.valueId==p.f.left && q.typeId==p.f.actualType)) "final A inferred proof"
     let r←ClosedEdges.require (st.types.find? (fun q=>q.valueId==p.f.left && q.typeId==p.f.right)) "final A domain proof"
     unless p.proofs==[q.proofName,r.proofName] do throwError "A receipt name mismatch"
     validateTyped b q
     validateTyped b r
   | .E | .C =>
     let q←ClosedEdges.require (st.equals.find? (fun q=>q.leftId==p.f.left && q.rightId==p.f.right)) "final E/C proof"
     unless p.proofs==[q.edge.n] do throwError "E/C receipt name mismatch"
     validateEquality b q
 let roots:=st.prior.filter (fun q=>q.f.parent==0)
 unless roots.length==2 && roots.any (fun q=>q.f.id==d.headerId) && roots.any (fun q=>q.f.id==d.valueId) do
   throwError "source declaration root set mismatch"
 for p in st.prior do
   if p.f.parent != 0 then
     let q←ClosedEdges.require (lookupFrame st.prior p.f.parent) "source parent"
     unless q.f.children.contains p.f.id do throwError "omitted direct source child"
 let h←ClosedEdges.require (lookupFrame st.prior d.headerId) "actual header T witness"
 let v←ClosedEdges.require (lookupFrame st.prior d.valueId) "actual value T witness"
 unless h.f.mode==.T && h.f.left==d.typeVal && h.f.result==d.typeSort &&
        v.f.mode==.T && v.f.left==d.valueVal && v.f.result==d.inferred && d.inferred==d.typeVal do
   throwError "exact source root header/value typing mismatch"
 let stType←ClosedEdges.require (StockSource.read b.source d.typeExpr) "original frozen theorem header Expr"
 let stProof←ClosedEdges.require (StockSource.read b.source d.valueExpr) "original frozen theorem value Expr"
 let env←getEnv
 unless (env.find? cfg.targetName).isNone do throwError "forbidden preexisting target proof in verifier environment"
 unless stType==cfg.expectedType do throwError "independent authorized source target type mismatch"
 let actualType←ClosedEdges.readVal b d.typeVal
 let actualProof←ClosedEdges.readVal b d.valueVal
 let typeSort←ClosedEdges.readVal b d.typeSort
 unless typeSort==.sort .zero do throwError "source theorem header is not Prop"
 let _←ClosedEdges.declareEdge cfg.witnessPrefix "whole_source_header_binding" stType actualType
 let _←ClosedEdges.declareEdge cfg.witnessPrefix "whole_source_proof_binding" stProof actualProof
 let name:=cfg.outputName
 liftCoreM <| addDecl (.thmDecl {name,levelParams:=[],type:=stType,value:=stProof})
 unless (←collectAxioms name).isEmpty do throwError "source original proof axioms"
 let frameJson:=st.prior.reverse.map fun q=>Json.mkObj [
   ("id",toJson q.f.id),("mode",toJson (reprStr q.f.mode)),
   ("left",toJson q.f.left),("right",toJson q.f.right),("result",toJson q.f.result),
   ("proofs",toJson (q.proofs.map Name.toString))]
 IO.FS.writeFile "FrameWitnesses.json" (Json.arr frameJson.toArray).pretty
 logInfo m!"original frozen source header matched independent target-only authority, original target proof absent, runtime binding type/proof exact={(stType==actualType,stProof==actualProof)}"
 logInfo m!"all {st.prior.length} source frames structurally checked; {(st.prior.filter (fun p=>!(failed p.f))).length} positive source frames independently stock-certified; {(st.prior.filter (fun p=>failed p.f)).length} failed probes discarded without equality evidence; unique typed witnesses={st.types.length} (reuse={st.cacheTypeHits}), unique equality orientations={st.equals.length} (reuse={st.cacheEqHits})"

/-- Check independent target-only authority and exact original source/readback
binding before costly trace checking. This restricted mode refuses a
structurally different evaluated type or proof, even if convertible. -/
def exactBinding (cfg:Authority) (data:Data) (b:ClosedEdges.Bound) : CommandElabM Unit := do
 let d:=data.target
 unless d.name==cfg.targetName do throwError "wrong independently authorized structured target"
 let stType←ClosedEdges.require (StockSource.read b.source d.typeExpr) "original theorem header Expr"
 let stProof←ClosedEdges.require (StockSource.read b.source d.valueExpr) "original theorem proof Expr"
 unless stType==cfg.expectedType do throwError "wrong independent target type"
 let rt←ClosedEdges.readVal b d.typeVal
 let rv←ClosedEdges.readVal b d.valueVal
 unless stType==rt && stProof==rv do throwError "restricted exact source proof/type binding mismatch"
 let ts←ClosedEdges.readVal b d.typeSort
 unless ts==.sort .zero && d.inferred==d.typeVal do throwError "source theorem header/value typing root mismatch"
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def verify (cfg:Authority) (data:Data) : CommandElabM Unit := do
 let e←getEnv
 unless (e.find? cfg.targetName).isNone && (e.find? cfg.outputName).isNone do
   throwError "target proof must be absent at verifier entry"
 let t0←IO.monoMsNow
 let b←ClosedEdges.require (readback data) "whole closed trace readback"
 exactBinding cfg data b
 let t1←IO.monoMsNow
 let mut st:State := {}
 for (f,i) in data.frames.zipIdx do
   st←step cfg data b st f
   if (i+1)%50==0 then logInfo m!"certified source frames {i+1}"
 let t2←IO.monoMsNow
 finish cfg data b st data.target
 let t3←IO.monoMsNow
 logInfo m!"readback {t1-t0}ms; all-frame stock proof validation {t2-t1}ms; declaration binding {t3-t2}ms; total {t3-t0}ms"
end ClosedTraceVerifier
