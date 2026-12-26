import Peanis.Protocol
import CompactPA
open Lean Peanis CompactPA
namespace UntrustedPlan
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
partial def bits (n : Nat) : Key :=
 if n == 0 then [] else (n % 2 == 1) :: bits (n / 2)
abbrev M := StateT (Array Row) (Except String)
def emit (g : List Form) (p : Form) (h : Hint) : M Key := do
 let key := bits (← get).size
 modify (·.push ⟨key,g,p,h⟩)
 return key
partial def plan (g : List Form) (p : Form) (d : Proof) : M Key := do
 match d with
 | .hyp => emit g p .hyp
 | .law l => emit g p (.law l)
 | .intro x =>
   let .imp a b := p | throw "intro needs implication"
   let i ← plan (a::g) b x
   emit g p (.intro i)
 | .app a f x =>
   let fi ← plan g (.imp a p) f
   let xi ← plan g a x
   emit g p (.app a fi xi)
 | .dne x =>
   let i ← plan g p.neg.neg x
   emit g p (.dne i)
 | .genN x =>
   let .allN q := p | throw "gen needs allN"
   let i ← plan (g.map Form.upN) q x
   emit g p (.genN i)
 | .specN q t x =>
   let i ← plan g (.allN q) x
   emit g p (.specN q t i)
 | .subst q a b x y =>
   let i ← plan g (.eq a b) x
   let j ← plan g (q.atN a) y
   emit g p (.subst q a b i j)
 | .ind q => emit g p (.ind q)
 | .hole | .genS _ | .specS .. | .comp _ => throw "unsupported PA proof constructor"
def render (r : Row) : String :=
 "  ⟨" ++ reprStr r.key ++ ", " ++ reprStr r.ctx ++ ", " ++ reprStr r.goal ++ ", " ++ reprStr r.hint ++ "⟩"
def taskOnly (s : String) : Except String Form := do
 let .arr a ← Json.parse s | throw "task must be array"
 if a.size != 3 || a[0]? != some (.str "pa") then throw "not pinned PA task"
 let some j := a[1]? | throw "no target"
 Protocol.readForm j
def expect (e : Except String α) : IO α :=
 match e with | .ok a => pure a | .error s => throw (IO.userError s)
def authority (task out ns : String) : IO Unit := do
 let p ← expect (taskOnly (← IO.FS.readFile task))
 IO.FS.writeFile out ("import Peanis\nopen Peanis\nnamespace " ++ ns ++ "\ndef formula : Form :=\n  " ++ reprStr p ++ "\nend " ++ ns ++ "\n")
def produce (proof out ns : String) : IO Unit := do
 let r ← expect (Protocol.parse (← IO.FS.readFile proof))
 unless r.mode == .pa && r.issues.isEmpty do throw (IO.userError "untrusted producer failed")
 let (root,rows) ← expect ((plan [] r.goal r.cert).run #[])
 let text := "import CompactPA\nopen Peanis CompactPA\nnamespace " ++ ns ++ "\nset_option maxRecDepth 65536\nset_option maxHeartbeats 10000000\ndef rows : List Row := [\n" ++ String.intercalate ",\n" (rows.toList.map render) ++ "\n]\ndef root : Key := " ++ reprStr root ++ "\nend " ++ ns ++ "\n"
 IO.FS.writeFile out text
 IO.println s!"untrusted hint rows={rows.size}, source bytes={text.utf8ByteSize}"
end UntrustedPlan
def main : List String → IO UInt32
 | ["authority",task,out,ns] => do UntrustedPlan.authority task out ns; return 0
 | ["plan",proof,out,ns] => do UntrustedPlan.produce proof out ns; return 0
 | _ => do IO.eprintln "expected authority|plan INPUT OUTPUT NAMESPACE";return 1
