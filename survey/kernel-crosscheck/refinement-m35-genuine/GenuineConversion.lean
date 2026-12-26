import GenuineData
open Lean Elab Command StockSource GenuineData
namespace GenuineConversion

structure Bound where
 source : Table
 envs : Array RawEnv.RawSlots
 values : Table

def readback : Option Bound := do
 let ts ← decodeSource [] GenuineData.terms
 let es ← EnvArena.decode GenuineData.envs #[]
 let vs ← decodeValues ts (GenuineData.envs.map EnvArena.Row.rawId) es GenuineData.subs [] GenuineData.values
 return ⟨ts,es,vs⟩

#eval readback.map fun b=>(b.source.length,b.envs.size,b.values.length)

def require {α} (o:Option α) (what:String) : CommandElabM α :=
 match o with | some a=>pure a | none=>throwError "missing or rejected source readback: {what}"

def ktype (e:Expr) : CommandElabM Expr := do
 let env ← getEnv
 match Kernel.check env {} e with
 | .ok t=>pure t
 | .error _=>throwError "stock type check refused reconstructed expression"

def sortLevel (A:Expr) : CommandElabM Level := do
 match ←ktype A with
 | .sort u=>pure u
 | _=>throwError "expected carrier sort"

structure Edge where
 n : Name
 A : Expr
 u : Level
 l : Expr
 r : Expr

def ename (label:String) : Name := .str `GenuineConversion label

/-- Independent official stock kernel proof publication. The data adapter
cannot supply a proof axiom; proof is either actual Eq.refl or an explicitly
composed typed equality expression from previously checked edges. -/
def declareEdge (label:String) (l r:Expr) (proof:Option Expr:=none) : CommandElabM Edge := do
 let n:=ename label
 let A←ktype l
 let u←sortLevel A
 let B←ktype r
 let env←getEnv
 let .ok true:=Kernel.isDefEq env {} A B | throwError "carrier mismatch {label}"
 let ty:=mkAppN (.const `Eq [u]) #[A,l,r]
 let p:=proof.getD (mkAppN (.const `Eq.refl [u]) #[A,l])
 liftCoreM <| addDecl (.thmDecl {name:=n,levelParams:=[],type:=ty,value:=p})
 unless (←collectAxioms n).isEmpty do throwError "unexpected axiom in {label}"
 return ⟨n,A,u,l,r⟩

def transEdge (label:String) (a b:Edge) : CommandElabM Edge := do
 unless a.r==b.l do throwError "nonidentical source edge join {label}"
 let p:=mkAppN (.const `Eq.trans [a.u]) #[a.A,a.l,a.r,b.r,.const a.n [],.const b.n []]
 declareEdge label a.l b.r (some p)

def symEdge (label:String) (a:Edge) : CommandElabM Edge := do
 let p:=mkAppN (.const `Eq.symm [a.u]) #[a.A,a.l,a.r,.const a.n []]
 declareEdge label a.r a.l (some p)

def readVal (b:Bound) (v:Nat) : CommandElabM Expr :=
 require (read b.values v) s!"V{v}"

/-- Bind the actual source head and unfold_with intermediate to the exact
serialized stock definition body. Stock kernel separately verifies delta
then cheap-WHNF witness; if evaluator output is structurally different,
it must have its own independently verified bridge. -/
def deltaEdge (b:Bound) (i:Nat) (d:DU) : CommandElabM Edge := do
 let a←readVal b d.before
 let u←readVal b d.unfolded
 let z←readVal b d.after
 let args←d.args.mapM (readVal b)
 unless a == mkAppN (.const d.name d.levels) args.toArray do throwError "source delta input differs {i}"
 let expected←require (expectedUnfold b.source b.values d) "stock definition body"
 let p←declareEdge s!"delta_{i}_definition" a expected
 let p←if expected==u then pure p else do
    let q←declareEdge s!"delta_{i}_evaluated_body" expected u
    transEdge s!"delta_{i}_unfold" p q
 let q←declareEdge s!"delta_{i}_cheap_whnf" u z
 let result←transEdge s!"delta_{i}_bound" p q
 logInfo m!"delta frame {d.frame}: {d.before}->{d.unfolded}->{d.after}; body exact={expected==u}"
 return result

/-- Exact reconstructed major normalization and ordinary iota. For actual
changed-major Bool.rec, use independently checked major equality via genuine
congrArg proof to transfer the complete recursor application; then check
the stock canonical constructor iota. No untyped native boolean. -/
def iotaEdge (b:Bound) (i:Nat) (r:IR) : CommandElabM Edge := do
 let input←readVal b r.before
 let rhs←readVal b r.rhsValue
 let output←readVal b r.out
 let (x,f,z)←require (expectedIota b.source b.values r) "exact stock recursor RHS"
 unless input==x && rhs==f && output==z do
   throwError "actual raw iota input/RHS/output mismatch {i}: {(input==x,rhs==f,output==z)}"
 let oldMajor←readVal b r.rawMajor
 let newMajor←readVal b r.major
 let result←if oldMajor==newMajor then
   declareEdge s!"iota_{i}_bound" input output
 else do
   let mr←declareEdge s!"iota_{i}_major" oldMajor newMajor
   let args←r.args.mapM (readVal b)
   let head←readVal b r.head
   unless args[r.majorIndex]?==some oldMajor do throwError "major position mismatch"
   let norm:=mkAppN head (args.toArray.set! r.majorIndex newMajor)
   let body:=mkAppN head (args.toArray.set! r.majorIndex (.bvar 0))
   let fn:=Expr.lam .anonymous mr.A body .default
   let targetTy←ktype input
   let targetU←sortLevel targetTy
   let conj:=mkAppN (.const `congrArg [mr.u,targetU]) #[mr.A,targetTy,oldMajor,newMajor,fn,.const mr.n []]
   let transport←declareEdge s!"iota_{i}_major_transport" input norm (some conj)
   let ordinary←declareEdge s!"iota_{i}_ordinary" norm output
   transEdge s!"iota_{i}_bound" transport ordinary
 logInfo m!"iota frame {r.frame}: {r.recName}/{r.ctor} {r.before}->{r.out}; raw Major {r.rawMajor}->{r.major}"
 return result

def rootChain (b:Bound) (frame l r:Nat) (edges:List (Nat×Edge)) : CommandElabM Edge := do
 let xs:=(edges.filter (·.1==frame)).map Prod.snd
 let q←require xs.head? "initial delta edge"
 let mut p:=q
 let mut i:=0
 for a in xs.drop 1 do
   p←transEdge s!"frame_{frame}_compose_{i}" p a
   i:=i+1
 let lhs←readVal b l
 let rhs←readVal b r
 unless p.l==rhs && p.r==lhs do throwError "source root pair mismatch"
 symEdge s!"frame_{frame}_exact" p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
run_cmd do
 let b←require readback "closed exact projection/closure readback"
 let mut edges : List (Nat×Edge):=[]
 for (d,i) in GenuineData.deltas.zipIdx do
   let q←deltaEdge b i d
   edges:=edges++[(d.frame,q)]
 for (r,i) in GenuineData.iotas.zipIdx do
   let _←iotaEdge b i r
 for (f,l,r) in GenuineData.frames do
   let e←rootChain b f l r edges
   logInfo m!"independently checked exact genuine receipt root C{f}: {e.n}"

#print axioms frame_95_exact
#print axioms frame_123_exact
end GenuineConversion