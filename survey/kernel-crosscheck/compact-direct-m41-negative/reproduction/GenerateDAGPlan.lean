import PlanProducer
import Peanis.Protocol
import Std.Data.HashMap
open Lean Peanis CompactPA
namespace TableProducer
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure S where
 rows : Array String := #[]
 lines : Std.HashMap String Nat := {}
 termMemo : Std.HashMap USize Nat := {}
 termPins : Array Peanis.Term := #[]
 formMemo : Std.HashMap USize Nat := {}
 formPins : Array Form := #[]
 lawMemo : Std.HashMap USize Nat := {}
 lawPins : Array Law := #[]
 ctxMemo : Std.HashMap USize Nat := {}
 ctxPins : Array (List Form) := #[]
abbrev M := StateM S

def emit (tag : String) (args : List String) : M Nat := do
 let line := String.intercalate " " (tag::args)
 let s ← get
 if let some i := s.lines[line]? then return i
 let i:=s.rows.size
 set {s with rows:=s.rows.push line, lines:=s.lines.insert line i}
 return i
def node (tag : String) (args : List Nat := []) : M Nat :=
 emit tag (args.map toString)

-- Pointer addresses are ONLY untrusted producer memo hints. Their referents
-- are retained in pin arrays for the generation lifetime. Structural short
-- constructor lines are also interned by exact string. Every produced PA
-- certificate must independently match the original in the stock kernel.
unsafe def tm (t : Peanis.Term) : M Nat := do
 let p:=ptrAddrUnsafe t
 if let some i := (←get).termMemo[p]? then return i
 let i ← match t with
  | .var n=>emit "v" ["n"++toString n]
  | .zero=>node "z"
  | .succ x=>do node "s" [←tm x]
  | .add a b=>do node "+" [←tm a,←tm b]
  | .mul a b=>do node "*" [←tm a,←tm b]
 modify fun s=>{s with termMemo:=s.termMemo.insert p i, termPins:=s.termPins.push t}
 return i

unsafe def fm (x : Form) : M Nat := do
 let p:=ptrAddrUnsafe x
 if let some i := (←get).formMemo[p]? then return i
 let i ← match x with
  | .bot=>node "bot"
  | .eq a b=>do node "=" [←tm a,←tm b]
  | .mem a n=>do emit "in" [toString (←tm a),"n"++toString n]
  | .imp a b=>do node "imp" [←fm a,←fm b]
  | .allN a=>do node "all" [←fm a]
  | .allS a=>do node "allS" [←fm a]
 modify fun s=>{s with formMemo:=s.formMemo.insert p i, formPins:=s.formPins.push x}
 return i

unsafe def law (l : Law) : M Nat := do
 let p:=ptrAddrUnsafe l
 if let some i := (←get).lawMemo[p]? then return i
 let i ← match l with
  | .refl t=>do node "refl" [←tm t]
  | .injective a b=>do node "inj" [←tm a,←tm b]
  | .nonzero a=>do node "nz" [←tm a]
  | .addZero a=>do node "add0" [←tm a]
  | .addSucc a b=>do node "addS" [←tm a,←tm b]
  | .mulZero a=>do node "mul0" [←tm a]
  | .mulSucc a b=>do node "mulS" [←tm a,←tm b]
 modify fun s=>{s with lawMemo:=s.lawMemo.insert p i, lawPins:=s.lawPins.push l}
 return i

unsafe def ctx (g : List Form) : M Nat := do
 let p:=ptrAddrUnsafe g
 if let some i := (←get).ctxMemo[p]? then return i
 let i ← match g with
  | []=>node "cn"
  | x::xs=>do node "cc" [←fm x,←ctx xs]
 modify fun s=>{s with ctxMemo:=s.ctxMemo.insert p i, ctxPins:=s.ctxPins.push g}
 return i

def ky : Key → M Nat
 | []=>node "kn"
 | b::ks=>do node "kc" [←node (if b then "b1" else "b0"),←ky ks]
unsafe def hint : Hint → M Nat
 | .hyp=>node "hyp"
 | .law l=>do node "law" [←law l]
 | .intro d=>do node "intro" [←ky d]
 | .app a f x=>do node "mp" [←fm a,←ky f,←ky x]
 | .dne d=>do node "dne" [←ky d]
 | .genN d=>do node "gen" [←ky d]
 | .specN p t d=>do node "spec" [←fm p,←tm t,←ky d]
 | .subst p a b e d=>do node "subst" [←fm p,←tm a,←tm b,←ky e,←ky d]
 | .ind p=>do node "ind" [←fm p]
unsafe def row (r : Row) : M Nat := do
 node "row" [←ky r.key,←ctx r.ctx,←fm r.goal,←hint r.hint]

unsafe def table (xs : Array Row) : M Nat := do
 let ids ← xs.mapM row
 let mut tail ← node "rn"
 for i in ids.reverse do tail ← node "rc" [i,tail]
 return tail

unsafe def produce (proof task out : String) : IO Unit := do
 let t0 ← IO.monoMsNow
 let r ← UntrustedPlan.expect (Protocol.parse (←IO.FS.readFile proof))
 let t ← UntrustedPlan.expect (Protocol.parse (←IO.FS.readFile task))
 unless r.mode==.pa && t.mode==.pa && r.goal==t.goal && r.issues.isEmpty && r.ok do
   throw (IO.userError "task/producer mismatch or not a valid PA request")
 let t1 ← IO.monoMsNow
 let (linked,standalone) := Peanis.Export.sourceCheckedPair r.goal r.cert
 IO.FS.writeFile (out++"/OriginalLinked.lean") linked
 IO.FS.writeFile (out++"/OriginalStandalone.lean") standalone
 let t2 ← IO.monoMsNow
 let (root,rows) ← UntrustedPlan.expect ((UntrustedPlan.plan [] r.goal r.cert).run #[])
 let t3 ← IO.monoMsNow
 let (last, s) := (table rows).run {}
 unless last+1==s.rows.size do throw (IO.userError "compact row list not final table root")
 let text := "namespace CompactHints\nset_option maxRecDepth 32768\nset_option maxHeartbeats 32000000\ndef rows : List CompactPA.Row := compact_plan_table% \""++
    String.intercalate "\n" s.rows.toList++"\"\ndef root : CompactPA.Key := "++reprStr root++"\nend CompactHints\n"
 IO.FS.writeFile (out++"/Hints.lean.txt") text
 let t4 ← IO.monoMsNow
 IO.println s!"parse/check {t1-t0}ms; original serialization {t2-t1}ms; plan {t3-t2}ms; DAG table {t4-t3}ms; rows {rows.size}; table nodes {s.rows.size}; hint bytes {text.utf8ByteSize}"
end TableProducer
unsafe def main : List String → IO UInt32
 | [proof,task,out]=>do TableProducer.produce proof task out;return 0
 | _=>do IO.eprintln "expected PROOF TASK OUTPUT_DIRECTORY";return 1
