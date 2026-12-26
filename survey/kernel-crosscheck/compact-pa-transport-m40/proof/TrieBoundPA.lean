import BoundPA
import FrameTrie
open Lean WholeSource StockSource Peanis
namespace TrieBoundPA
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def rootOK (xs : FrameTrie.Store) (fs : List Frame) (d : Target) : Bool :=
 let roots := fs.filter (fun f=>f.parent==0)
 roots.length==2 && d.headerId != d.valueId &&
 roots.any (fun f=>f.id==d.headerId) && roots.any (fun f=>f.id==d.valueId) &&
 fs.all (fun f=>if f.parent==0 then true else
   match FrameTrie.get xs f.parent with
   | none=>false
   | some q=>q.children.contains f.id) &&
 (match FrameTrie.get xs d.headerId, FrameTrie.get xs d.valueId with
  | some h,some v => h.mode==.T && h.left==d.typeVal && h.result==d.typeSort &&
      v.mode==.T && v.left==d.valueVal && v.result==d.inferred && d.inferred==d.typeVal
  | _,_ => false)

def nativeGate (data : Data) (name : Name) (p : Form) : Bool :=
 match FrameTrie.run data.frames, ClosedTraceVerifierProved.readback data with
 | some xs,some b =>
   rootOK xs data.frames data.target &&
   data.frames.all (BoundPA.scopeOK data b) &&
   BoundPA.binding b data.target name (BoundPA.header p)
 | _,_ => false

theorem nativeGate_sound {data name p} (h : nativeGate data name p=true) :
 ∃ xs b, FrameTrie.run data.frames=some xs ∧
   ClosedTraceVerifierProved.readback data=some b ∧
   FastNativeEnvelope.RefOK [] data.frames ∧
   FrameTrie.Consistent xs data.frames.reverse ∧
   rootOK xs data.frames data.target=true ∧
   data.frames.all (BoundPA.scopeOK data b)=true ∧
   BoundPA.BoundClaim b data.target name (BoundPA.header p) := by
 unfold nativeGate at h
 cases hx:FrameTrie.run data.frames
 · simp [hx] at h
 · rename_i xs
   cases hb:ClosedTraceVerifierProved.readback data
   · simp [hx,hb] at h
   · rename_i b
     simp [hx,hb,Bool.and_eq_true] at h
     have ht := FrameTrie.run_sound hx
     exact ⟨xs,b,rfl,rfl,ht.1,ht.2,h.1.1,by simpa using h.1.2,BoundPA.binding_sound h.2⟩

def accepted (data : Data) (name : Name) (p : Form) (rows : List CompactPA.Row)
    (root : CompactPA.Key) : Option Proof :=
 if nativeGate data name p then CompactPA.verified p rows root else none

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
 ∃ b : ClosedEdges.Bound, read b.source data.target.typeExpr=some (BoundPA.header p) ∧
      read b.values data.target.typeVal=some (BoundPA.header p) ∧ data.target.name=name := by
 obtain ⟨xs,b,hx,hb,hr,hc,hh,hs,hbound⟩ := nativeGate_sound (accepted_sound h).2
 exact ⟨b,hbound.2.1,hbound.2.2.1,hbound.1⟩

#print axioms nativeGate_sound
#print axioms accepted_sound
#print axioms accepted_derives
#print axioms accepted_exact_header
end TrieBoundPA
