import ClosedSource
open Lean Elab Command StockSource
namespace ClosedEdges
structure Bound where
 source : Table
 envs : Array RawEnv.RawSlots
 values : Table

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

def ename (prefixName:Name) (label:String) : Name := .str prefixName label

/-- Independent official stock kernel proof publication. The data adapter
cannot supply a proof axiom; proof is either actual Eq.refl or an explicitly
composed typed equality expression from previously checked edges. -/
def declareEdge (prefixName:Name) (label:String) (l r:Expr) (proof:Option Expr:=none) : CommandElabM Edge := do
 let n:=ename prefixName label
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

def transEdge (prefixName:Name) (label:String) (a b:Edge) : CommandElabM Edge := do
 unless a.r==b.l do throwError "nonidentical source edge join {label}"
 let p:=mkAppN (.const `Eq.trans [a.u]) #[a.A,a.l,a.r,b.r,.const a.n [],.const b.n []]
 declareEdge prefixName label a.l b.r (some p)

def symEdge (prefixName:Name) (label:String) (a:Edge) : CommandElabM Edge := do
 let p:=mkAppN (.const `Eq.symm [a.u]) #[a.A,a.l,a.r,.const a.n []]
 declareEdge prefixName label a.r a.l (some p)

def readVal (b:Bound) (v:Nat) : CommandElabM Expr :=
 require (read b.values v) s!"V{v}"

end ClosedEdges
