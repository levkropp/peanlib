import FastNativeEnvelope
import ClosedTraceVerifierProved
import ExactRaw
import CompactPAReplay
open Lean WholeSource StockSource Peanis
namespace BoundPA
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false

def c (n : Name) (ls : List Level := []) := Expr.const n ls
def app (n : Name) (args : Array Expr) (ls : List Level := []) := mkAppN (c n ls) args
def term : Peanis.Term → Expr
 | .var n=>app `Peanis.Term.var #[.lit (.natVal n)]
 | .zero=>c `Peanis.Term.zero
 | .succ x=>app `Peanis.Term.succ #[term x]
 | .add x y=>app `Peanis.Term.add #[term x,term y]
 | .mul x y=>app `Peanis.Term.mul #[term x,term y]
def form : Form → Expr
 | .bot=>c `Peanis.Form.bot
 | .eq x y=>app `Peanis.Form.eq #[term x,term y]
 | .mem x y=>app `Peanis.Form.mem #[term x,.lit (.natVal y)]
 | .imp x y=>app `Peanis.Form.imp #[form x,form y]
 | .allN x=>app `Peanis.Form.allN #[form x]
 | .allS x=>app `Peanis.Form.allS #[form x]
def header (p : Form) : Expr :=
 app `Peanis.Derives #[c `Peanis.Theory.pa,app `List.nil #[c `Peanis.Form] [.zero],form p]

/-- Pure exact syntax binding, distinct from typechecking native proof.
Source and runtime header must both equal independently authorized PA
header. Source/runtime value readbacks must be structurally identical. -/
def binding (b : ClosedEdges.Bound) (t : Target) (name : Name) (expected : Expr) : Bool :=
 match read b.source t.typeExpr, read b.values t.typeVal, read b.source t.valueExpr,
       read b.values t.valueVal, read b.values t.typeSort with
 | some s,some r,some sv,some rv,some u =>
   decide (t.name=name) && ExactRaw.expr s expected && ExactRaw.expr r expected &&
   ExactRaw.expr sv rv && ExactRaw.expr u (.sort .zero) && decide (t.inferred=t.typeVal)
 | _,_,_,_,_=>false

def BoundClaim (b : ClosedEdges.Bound) (t : Target) (name : Name) (expected : Expr) : Prop :=
 t.name=name ∧
 read b.source t.typeExpr=some expected ∧ read b.values t.typeVal=some expected ∧
 (∃ value, read b.source t.valueExpr=some value ∧ read b.values t.valueVal=some value) ∧
 read b.values t.typeSort=some (.sort .zero) ∧ t.inferred=t.typeVal

theorem binding_sound {b t name expected} (h : binding b t name expected=true) :
 BoundClaim b t name expected := by
 unfold binding at h
 cases hs:read b.source t.typeExpr <;> simp only [hs] at h
 · simp at h
 · rename_i s
   cases hr:read b.values t.typeVal <;> simp only [hr] at h
   · simp at h
   · rename_i r
     cases hv:read b.source t.valueExpr <;> simp only [hv] at h
     · simp at h
     · rename_i sv
       cases hw:read b.values t.valueVal <;> simp only [hw] at h
       · simp at h
       · rename_i rv
         cases hu:read b.values t.typeSort <;> simp only [hu] at h
         · simp at h
         · rename_i u
           simp [Bool.and_eq_true] at h
           obtain ⟨⟨⟨⟨⟨hn,he⟩,hrx⟩,hvx⟩,hux⟩,hi⟩ := h
           have heq := ExactRaw.expr_sound he
           have req := ExactRaw.expr_sound hrx
           have veq := ExactRaw.expr_sound hvx
           have ueq := ExactRaw.expr_sound hux
           exact ⟨hn, hs.trans (congrArg some heq), hr.trans (congrArg some req),
             ⟨sv,hv,hw.trans (congrArg some veq.symm)⟩,hu.trans (congrArg some ueq),hi⟩

def scopeOK (data : Data) (b : ClosedEdges.Bound) (f : Frame) : Bool :=
 match data.contexts.find? (fun q=>q.1==f.scope) with
 | none => false
 | some (_,ids) =>
   decide (ids=f.locals.map Prod.fst ∧ ids.Nodup) &&
   (if f.scope==0 then ids.isEmpty else
     f.locals.all (fun (_,ty)=>(read b.values ty).isSome) &&
     (ClosedEnvelope.failed f || (f.mode==.E && f.marker=="identity" && f.left==f.right)))

/-- Runtime source gate: exact prior structural envelope and complete
readback of the bounded source/arena data. A native success is never used
as a logical premise. This is a new proof-carrying restricted gate. -/
def nativeGate (data : Data) (name : Name) (p : Form) : Bool :=
 match FastNativeEnvelope.run data.frames, ClosedTraceVerifierProved.readback data with
 | some xs,some b =>
   FastNativeEnvelope.rootOK xs data.frames data.target &&
   data.frames.all (scopeOK data b) &&
   binding b data.target name (header p)
 | _,_ => false

theorem nativeGate_sound {data name p} (h : nativeGate data name p=true) :
 ∃ xs b, FastNativeEnvelope.run data.frames=some xs ∧
   ClosedTraceVerifierProved.readback data=some b ∧
   FastNativeEnvelope.RefOK [] data.frames ∧
   FastNativeEnvelope.Consistent xs data.frames.reverse ∧
   FastNativeEnvelope.rootOK xs data.frames data.target=true ∧
   data.frames.all (scopeOK data b)=true ∧
   BoundClaim b data.target name (header p) := by
 unfold nativeGate at h
 cases hx:FastNativeEnvelope.run data.frames
 · simp [hx] at h
 · rename_i xs
   cases hb:ClosedTraceVerifierProved.readback data
   · simp [hx,hb] at h
   · rename_i b
     simp [hx,hb,Bool.and_eq_true] at h
     have ht := FastNativeEnvelope.run_sound hx
     exact ⟨xs,b,rfl,rfl,ht.1,ht.2,h.1.1,by simpa using h.1.2,binding_sound h.2⟩

def accepted (data : Data) (name : Name) (p : Form) (rows : List CompactPA.Row)
    (root : CompactPA.Key) : Option Proof :=
 if nativeGate data name p then CompactPA.verified p rows root else none

/-- General certificate-based acceptance guarantee. No native inferred
typing, native equality, or forged successful memo is used for PA logic. -/
theorem accepted_sound {data name p rows root d}
 (h : accepted data name p rows root=some d) :
  accept .pa p d=true ∧ nativeGate data name p=true := by
 unfold accepted at h
 cases hg:nativeGate data name p
 · rw [hg] at h;cases h
 · rw [hg] at h
   exact ⟨CompactPA.verify_sound h,rfl⟩

theorem accepted_derives {data name p rows root d}
 (h : accepted data name p rows root=some d) : Derives .pa [] p :=
 (accept_iff.mp ⟨d,(accepted_sound h).1⟩).2.2

theorem accepted_exact_header {data name p rows root d}
 (h : accepted data name p rows root=some d) :
 ∃ b : ClosedEdges.Bound, read b.source data.target.typeExpr=some (header p) ∧
      read b.values data.target.typeVal=some (header p) ∧ data.target.name=name := by
 obtain ⟨xs,b,hx,hb,hr,hc,hh,hs,hbound⟩ := nativeGate_sound (accepted_sound h).2
 exact ⟨b,hbound.2.1,hbound.2.2.1,hbound.1⟩

#print axioms binding_sound
#print axioms nativeGate_sound
#print axioms accepted_sound
#print axioms accepted_derives
#print axioms accepted_exact_header
end BoundPA
