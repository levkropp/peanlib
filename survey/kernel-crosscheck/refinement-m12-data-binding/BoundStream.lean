import VerifierCore
namespace PAData
open Peanis

def tags : Array Tag := #[.termVar,.termZero,.termSucc,.termAdd,.termMul,
  .formBot,.formEq,.formMem,.formImp,.formAllN,.formAllS,
  .lawRefl,.lawInjective,.lawNonzero,.lawAddZero,.lawAddSucc,.lawMulZero,.lawMulSucc,
  .proofHole,.proofHyp,.proofLaw,.proofIntro,.proofApp,.proofDne,.proofGenN,.proofGenS,
  .proofSpecN,.proofSpecS,.proofSubst,.proofInd,.proofComp]

def decimal (s : String) : Except String Nat := do
  let n ← s.toNat?.toResult "nondecimal integer"
  if toString n != s then throw "noncanonical decimal"
  return n

def parseNode (line : String) (i : Nat) : Except String DataNode := do
  match line.splitOn " " with
  | ["N",n] => return .nat (← decimal n)
  | ["C",n] =>
    let t ← decimal n
    let tag ← tags[t]?.toResult "unknown tag"
    return .constant tag
  | ["A",f,a] =>
    let fi ← decimal f
    let ai ← decimal a
    if fi >= i || ai >= i then throw "not prior row IDs"
    return .app fi ai
  | _ => throw "bad data row"

structure ParsedStream where
  nodes : List DataNode
  targetId : Nat
  certId : Nat

def parseStream (input : String) : Except String ParsedStream := do
  match input.splitOn "
" with
  | header :: lines =>
    let ["M12-CONSTRUCTOR-1",sz] := header.splitOn " " | throw "bad stream header"
    let n ← decimal sz
    if lines.length != n+3 then throw "wrong row count or trailing content"
    let nodes ← (lines.take n).zipIdx.mapM fun (line,i) => parseNode line i
    let [t,p,""] := lines.drop n | throw "missing final LF or roots"
    let ["T",tg] := t.splitOn " " | throw "missing target root"
    let ["P",pf] := p.splitOn " " | throw "missing certificate root"
    let ti ← decimal tg
    let pi ← decimal pf
    if ti >= n || pi >= n then throw "root out of range"
    return ⟨nodes,ti,pi⟩
  | [] => throw "empty stream"

structure BoundSelection (parsed : ParsedStream) where
  roots : RootData
  selected : selectRoots parsed.nodes parsed.targetId parsed.certId = some roots

def selectBound (parsed : ParsedStream) : Option (BoundSelection parsed) :=
  match h : selectRoots parsed.nodes parsed.targetId parsed.certId with
  | some r => some ⟨r,h⟩
  | none => none

/-- Successful source-level verifier returns an actual stock-proved PA
derivation indexed by the precise source-bound data root. -/
structure BoundAcceptance (parsed : ParsedStream) where
  selected : BoundSelection parsed
  accepted : accept .pa selected.roots.target selected.roots.certificate = true
  proof : Derives .pa [] selected.roots.target

def checkBound (parsed : ParsedStream) : Option (BoundAcceptance parsed) := do
  let s ← selectBound parsed
  if h : accept .pa s.roots.target s.roots.certificate then
    return ⟨s,h,(accept_iff.mp ⟨s.roots.certificate,h⟩).2.2⟩
  else none

theorem acceptance_sound {parsed : ParsedStream} {r : BoundAcceptance parsed}
    (_ : checkBound parsed = some r) :
    (runTrees parsed.nodes #[])[parsed.targetId]?.join = some (quoteForm r.selected.roots.target) ∧
    (runTrees parsed.nodes #[])[parsed.certId]?.join = some (quoteProof r.selected.roots.certificate) ∧
    accept .pa r.selected.roots.target r.selected.roots.certificate = true ∧
    Derives .pa [] r.selected.roots.target := by
  have h := roots_sound r.selected.selected
  exact ⟨h.1,h.2,r.accepted,r.proof⟩

#print axioms parseStream
#print axioms checkBound
#print axioms acceptance_sound
end PAData