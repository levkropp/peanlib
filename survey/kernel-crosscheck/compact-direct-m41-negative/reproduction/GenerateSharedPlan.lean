import PlanProducer
import Peanis.Protocol
import Std.Data.HashMap
open Lean Peanis CompactPA
namespace SharedCompactProducer
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure RenderState where
 forms : Std.HashMap String Nat := {}
 formDecls : Array String := #[]
 contexts : Std.HashMap (Nat×Nat) Nat := {}
 ctxDecls : Array String := #["def ctx_0 : List Peanis.Form := []"]
 laws : Std.HashMap String Nat := {}
 lawDecls : Array String := #[]
 terms : Std.HashMap String Nat := {}
 termDecls : Array String := #[]

abbrev RenderM := StateM RenderState

def internForm (p : Form) : RenderM Nat := do
 let key := reprStr p
 let s ← get
 if let some i := s.forms[key]? then return i
 let i := s.formDecls.size
 set {s with forms:=s.forms.insert key i, formDecls:=s.formDecls.push ("def fm_"++toString i++" : Peanis.Form :=\n  "++key)}
 return i

def internTerm (t : Peanis.Term) : RenderM Nat := do
 let key := reprStr t
 let s ← get
 if let some i := s.terms[key]? then return i
 let i := s.termDecls.size
 set {s with terms:=s.terms.insert key i, termDecls:=s.termDecls.push ("def tm_"++toString i++" : Peanis.Term :=\n  "++key)}
 return i

def internLaw (l : Law) : RenderM Nat := do
 let key := reprStr l
 let s ← get
 if let some i := s.laws[key]? then return i
 let i := s.lawDecls.size
 set {s with laws:=s.laws.insert key i, lawDecls:=s.lawDecls.push ("def law_"++toString i++" : Peanis.Law :=\n  "++key)}
 return i

def internCtx : List Form → RenderM Nat
 | []=>pure 0
 | p::ps=>do
   let tail ← internCtx ps
   let head ← internForm p
   let s ← get
   let key := (head,tail)
   if let some i := s.contexts[key]? then return i
   let i := s.ctxDecls.size
   set {s with contexts:=s.contexts.insert key i, ctxDecls:=s.ctxDecls.push (s!"def ctx_{i} : List Peanis.Form := fm_{head} :: ctx_{tail}")}
   return i

def hintText : Hint → RenderM String
 | .hyp=>pure ".hyp"
 | .law l=>do return s!".law law_{←internLaw l}"
 | .intro d=>pure (".intro "++reprStr d)
 | .app a f x=>do return s!".app fm_{←internForm a} {reprStr f} {reprStr x}"
 | .dne d=>pure (".dne "++reprStr d)
 | .genN d=>pure (".genN "++reprStr d)
 | .specN p t d=>do return s!".specN fm_{←internForm p} tm_{←internTerm t} {reprStr d}"
 | .subst p a b e d=>do
   let pi ← internForm p
   let ai ← internTerm a
   let bi ← internTerm b
   return s!".subst fm_{pi} tm_{ai} tm_{bi} {reprStr e} {reprStr d}"
 | .ind p=>do return s!".ind fm_{←internForm p}"

def rowText (r : Row) : RenderM String := do
 let c ← internCtx r.ctx
 let g ← internForm r.goal
 let h ← hintText r.hint
 return s!"  ⟨{reprStr r.key}, ctx_{c}, fm_{g}, {h}⟩"

def renderRows (rows : Array Row) (root : Key) : String × (Nat×Nat×Nat×Nat) := Id.run do
 let (strings,s) := (rows.mapM rowText).run {}
 let mut chunks := #[]
 let mut keys := #[]
 for i in [:strings.size:128] do
   let key := s!"rows_{i/128}"
   keys := keys.push key
   chunks := chunks.push ("def "++key++" : List CompactPA.Row := [\n"++
      String.intercalate ",\n" (strings.extract i (min (i+128) strings.size)).toList++"\n]")
 let text := "namespace CompactHints\nset_option maxRecDepth 32768\nset_option maxHeartbeats 32000000\n"++
   String.intercalate "\n" (s.formDecls.toList++s.termDecls.toList++s.lawDecls.toList++s.ctxDecls.toList++chunks.toList)++
   "\ndef rows : List CompactPA.Row := "++String.intercalate " ++ " keys.toList++
   "\ndef root : CompactPA.Key := "++reprStr root++"\nend CompactHints\n"
 return (text,s.formDecls.size,s.ctxDecls.size,s.termDecls.size,s.lawDecls.size)

def produce (proof task out : String) : IO Unit := do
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
 let (hints,nf,nc,nt,nl) := renderRows rows root
 IO.FS.writeFile (out++"/Hints.lean.txt") hints
 let t4 ← IO.monoMsNow
 IO.println s!"parse/check {t1-t0}ms; original serialization {t2-t1}ms; plan {t3-t2}ms; shared hints {t4-t3}ms; rows {rows.size}; forms {nf}; contexts {nc}; terms {nt}; laws {nl}; hint bytes {hints.utf8ByteSize}"

end SharedCompactProducer
def main : List String → IO UInt32
 | [proof,task,out]=>do SharedCompactProducer.produce proof task out;return 0
 | _=>do IO.eprintln "expected PROOF TASK OUTPUT_DIRECTORY";return 1
