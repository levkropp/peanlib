import CWSignedReplay
import GraphBridge
import Lean.Elab.Command
namespace Peanlib.CalkinWilfSigned
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Zr (z g h:Nat):Prop:=nPair (z=0) (nPair (g=0) (h=0))
abbrev Ps (z g h:Nat):Prop:=nPair (g=1) (z=2*h+1)
abbrev Ng (z g h:Nat):Prop:=nPair (g=2) (z=2*h+2)
abbrev Code (z g h:Nat):Prop:=(Zr z g h→False)→(Ps z g h→False)→Ng z g h
abbrev T0:=Code 0 0 0
abbrev T1:=∀ h,Code (2*h+1) 1 h
abbrev T2:=∀ h,Code (2*h+2) 2 h
abbrev T3:=∀ z,nEx fun g=>nEx fun h=>Code z g h
abbrev T4:=∀ z g h g2 h2,Code z g h→Code z g2 h2→nPair (g=g2) (h=h2)
abbrev T5:=∀ z z2 g h,Code z g h→Code z2 g h→z=z2
abbrev Bundle:=nPair T0 (nPair T1 (nPair T2 (nPair T3 (nPair T4 T5))))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `CWSignedReplay.exportedNegative | throwError "missing signed PA export"
 let ty:=mkConst `Peanlib.CalkinWilfSigned.Bundle
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "signed PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.CalkinWilfSigned.certified,levelParams:=[],type:=ty,value:=mkConst `CWSignedReplay.exportedNegative})
theorem first {A B:Prop}[Stable A](h:nPair A B):A := Stable.take (fun no=>h (fun a _=>no a))
theorem tail {A B:Prop}[Stable B](h:nPair A B):B := Stable.take (fun no=>h (fun _ b=>no b))
instance negStable (A:Prop):Stable (A→False):=⟨fun h a=>h (fun no=>no a)⟩
instance nExStable (P:Nat→Prop):Stable (nEx P):=⟨fun h no=>h (fun p=>p no)⟩
theorem zeroLaw:T0:=first certified
theorem posLaw:T1:=first (tail certified)
theorem negLaw:T2:=first (tail (tail certified))
theorem totalLaw:T3:=first (tail (tail (tail certified)))
theorem decodeUnique:T4:=first (tail (tail (tail (tail certified))))
theorem encodeUnique:T5:=tail (tail (tail (tail (tail certified))))
#print axioms certified
#print axioms zeroLaw
#print axioms posLaw
#print axioms negLaw
#print axioms totalLaw
#print axioms decodeUnique
#print axioms encodeUnique
end Peanlib.CalkinWilfSigned