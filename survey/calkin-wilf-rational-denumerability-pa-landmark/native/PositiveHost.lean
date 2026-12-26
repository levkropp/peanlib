import Replay
import GraphBridge
import Mathlib.SetTheory.Cardinal.Rat
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.CalkinWilf
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev C (a b:Nat):Prop := ∀ d,nDvd d a→nDvd d b→d=1
abbrev L (n a b p c d:Nat):Prop := nPair (p=2*n) (nPair (c=a) (d=a+b))
abbrev R (n a b p c d:Nat):Prop := nPair (p=2*n+1) (nPair (c=a+b) (d=b))
abbrev Child (n a b p c d:Nat):Prop := (L n a b p c d→False)→R n a b p c d
abbrev Rule (l A B C D E F:Nat):Prop := ∀ i n a b p c d,nle i.succ l→nCell A B i n→nCell C D i a→nCell E F i b→nCell A B i.succ p→nCell C D i.succ c→nCell E F i.succ d→Child n a b p c d
abbrev Trace (l n a b:Nat):Prop := nEx fun A=>nEx fun B=>nEx fun C=>nEx fun D=>nEx fun E=>nEx fun F=>nPair (nCell A B 0 1) (nPair (nCell C D 0 1) (nPair (nCell E F 0 1) (nPair (Rule l A B C D E F) (nPair (nCell A B l n) (nPair (nCell C D l a) (nCell E F l b))))))
abbrev CW (n a b:Nat):Prop := nEx fun l=>Trace l n a b
abbrev Valid (n a b:Nat):Prop := nPair (nle 1 n) (nPair (nle 1 a) (nPair (nle 1 b) (C a b)))
abbrev Uniq (n a b h x y:Nat):Prop := nPair (n=h→nPair (a=x) (b=y)) (a=x→b=y→n=h)
abbrev T0 := CW 1 1 1
abbrev T1 := ∀ n a b p c d,CW n a b→Child n a b p c d→CW p c d
abbrev T2 := ∀ n a b,CW n a b→Valid n a b
abbrev T3 := ∀ n,nle 1 n→nEx fun a=>nEx fun b=>CW n a b
abbrev T4 := ∀ a b,nle 1 a→nle 1 b→C a b→nEx fun n=>CW n a b
abbrev T5 := ∀ p c d n a b q u w h x y,Child p c d n a b→Child q u w h x y→n=h→p=q
abbrev T6 := ∀ p c d n a b q u w h x y,nle 1 c→nle 1 d→nle 1 u→nle 1 w→Child p c d n a b→Child q u w h x y→a=x→b=y→nPair (c=u) (d=w)
abbrev T7 := ∀ p c d n a b,nle 1 p→Child p c d n a b→nle p.succ n
abbrev T8 := ∀ p c d n a b,nle 1 c→nle 1 d→Child p c d n a b→a≠b
abbrev T9 := ∀ n a b h x y,CW n a b→CW h x y→Uniq n a b h x y
abbrev Bundle := nPair T0 (nPair T1 (nPair T2 (nPair T3 (nPair T4 (nPair T5 (nPair T6 (nPair T7 (nPair T8 T9))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env←getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.CalkinWilf.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "Calkin-Wilf full positive PA target mismatch"
  addDecl (.thmDecl {name:=`Peanlib.CalkinWilf.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem first {A B:Prop}[Stable A](h:nPair A B):A := Stable.take (fun no=>h (fun a _=>no a))
theorem tail {A B:Prop}[Stable B](h:nPair A B):B := Stable.take (fun no=>h (fun _ b=>no b))
-- These negative formulas are stable; no choice enters the PA claim.
instance negStable (A:Prop) : Stable (A→False) := ⟨fun h a=>h (fun no=>no a)⟩
instance nExStable (P:Nat→Prop) : Stable (nEx P) := ⟨fun h no=>h (fun p=>p no)⟩
theorem valid : T2 := first (tail (tail certified))
theorem decodeLaw : T3 := first (tail (tail (tail certified)))
theorem rankLaw : T4 := first (tail (tail (tail (tail certified))))
theorem uniqueLaw : T9 := tail (tail (tail (tail (tail (tail (tail (tail (tail certified))))))))
#print axioms certified
#print axioms valid
#print axioms decodeLaw
#print axioms rankLaw
#print axioms uniqueLaw
end Peanlib.CalkinWilf