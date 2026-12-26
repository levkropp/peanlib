import CompactTransport
import TrieBoundPA
open Lean WholeSource Peanis
namespace TransportGate
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def acceptPacket (wire trace bytes : String) (name : Name) (p : Form)
    (rows : List CompactPA.Row) (root : CompactPA.Key) : Except String Proof := do
 let data ← CompactTransport.decodePinned wire trace bytes
 match TrieBoundPA.accepted data name p rows root with
 | none => throw "restricted native acceptance failed"
 | some d => pure d

theorem decodePinned_sound {wire trace bytes data}
 (h : CompactTransport.decodePinned wire trace bytes=.ok data) :
 ∃ j pkt, Json.parse bytes=.ok j ∧ CompactTransport.decode j=.ok pkt ∧
   pkt.wire=wire ∧ pkt.trace=trace ∧ data=pkt.data := by
 unfold CompactTransport.decodePinned at h
 cases hj:Json.parse bytes with
 | error e=>
   rw [hj] at h
   change Except.error e = Except.ok data at h
   cases h
 | ok j=>
   rw [hj] at h
   change ((CompactTransport.decode j).bind (fun pkt => match CompactTransport.pin wire trace pkt with | none=>Except.error "wrong independently expected native wire/trace identity" | some d=>Except.ok d))=Except.ok data at h
   cases hp:CompactTransport.decode j with
   | error e=>
     rw [hp] at h
     change Except.error e = Except.ok data at h
     cases h
   | ok pkt=>
     rw [hp] at h
     change (match CompactTransport.pin wire trace pkt with
      | none=>Except.error "wrong independently expected native wire/trace identity"
      | some d=>Except.ok d)=Except.ok data at h
     cases hi:CompactTransport.pin wire trace pkt with
     | none=>rw [hi] at h;cases h
     | some d=>
       rw [hi] at h
       cases h
       have hs:=CompactTransport.pin_sound hi
       exact ⟨j,pkt,rfl,hp,hs.1,hs.2.1,hs.2.2⟩
theorem acceptPacket_sound {wire trace bytes name p rows root d}
 (h : acceptPacket wire trace bytes name p rows root=.ok d) :
 accept .pa p d=true ∧
 ∃ data, CompactTransport.decodePinned wire trace bytes=.ok data ∧
   TrieBoundPA.nativeGate data name p=true := by
 unfold acceptPacket at h
 cases hd:CompactTransport.decodePinned wire trace bytes with
 | error e=>
   rw [hd] at h
   change Except.error e = Except.ok d at h
   cases h
 | ok data=>
   rw [hd] at h
   change (match TrieBoundPA.accepted data name p rows root with
    | none=>Except.error "restricted native acceptance failed"
    | some cert=>Except.ok cert)=Except.ok d at h
   cases ha:TrieBoundPA.accepted data name p rows root with
   | none=>rw [ha] at h;cases h
   | some cert=>
     rw [ha] at h
     cases h
     have hs:=TrieBoundPA.accepted_sound ha
     exact ⟨hs.1,data,rfl,hs.2⟩
theorem acceptPacket_derives {wire trace bytes name p rows root d}
 (h : acceptPacket wire trace bytes name p rows root=.ok d) : Derives .pa [] p :=
 (accept_iff.mp ⟨d,(acceptPacket_sound h).1⟩).2.2

theorem acceptPacket_binding {wire trace bytes name p rows root d}
 (h : acceptPacket wire trace bytes name p rows root=.ok d) :
 ∃ data j pkt b, Json.parse bytes=.ok j ∧ CompactTransport.decode j=.ok pkt ∧
   pkt.wire=wire ∧ pkt.trace=trace ∧ data=pkt.data ∧
   ClosedTraceVerifierProved.readback data=some b ∧
   BoundPA.BoundClaim b data.target name (BoundPA.header p) := by
 obtain ⟨_,data,hd,hg⟩:=acceptPacket_sound h
 obtain ⟨j,pkt,hj,hp,hw,ht,he⟩:=decodePinned_sound hd
 obtain ⟨xs,b,hx,hb,hr,hc,hh,hs,hbind⟩:=TrieBoundPA.nativeGate_sound hg
 exact ⟨data,j,pkt,b,hj,hp,hw,ht,he,hb,hbind⟩

#print axioms decodePinned_sound
#print axioms acceptPacket_sound
#print axioms acceptPacket_derives
#print axioms acceptPacket_binding
end TransportGate
