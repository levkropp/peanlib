import Replay
import Mathlib.NumberTheory.Divisors
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.DivisorPairSemantic
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev P (a b:Prop) := (a→b→False)→False
abbrev Ex (f:Nat→Prop) := (∀ k:Nat,f k→False)→False
abbrev L (a b:Nat) := Ex fun k=>a+k=b
abbrev Dvd (d n:Nat) := Ex fun k=>d*k=n
abbrev D (n d:Nat) := P (n≠0) (Dvd d n)
abbrev M (n d:Nat) := P (L 1 d) (P (L d n) (Dvd d n))
abbrev A (n a b:Nat) := P (n≠0) (a*b=n)
abbrev Q (n a b:Nat) := P (a=0→b=0) (L 1 a→Ex fun r=>P (L r.succ a) (a*b+r=n))
abbrev T (n a b:Nat) := P (M n a) (Q n a b)
abbrev IffPA (a b:Prop) := P (a→b) (b→a)
abbrev Bounds := ∀ n d:Nat,D n d→M n d
abbrev Active := ∀ n d:Nat,M n d→D n d
abbrev Right := ∀ n a b:Nat,IffPA (T n a b) (A n a b)
abbrev Left := ∀ n a b:Nat,IffPA (T n b a) (A n a b)
abbrev Fst := ∀ n a:Nat,IffPA (Ex fun b=>A n a b) (M n a)
abbrev Snd := ∀ n b:Nat,IffPA (Ex fun a=>A n a b) (M n b)
abbrev Swap := ∀ n a b:Nat,IffPA (A n a b) (A n b a)
abbrev Image := ∀ n b:Nat,IffPA (Ex fun a=>T n a b) (M n b)
abbrev Bundle := P Bounds (P Active (P Right (P Left (P Fst (P Snd (P Swap Image))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.DivisorPairSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "divisor pair PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.DivisorPairSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem bounds : Bounds := fun n d h no=>laws (fun v _=>v n d h no)
theorem active : Active := fun n d h no=>laws (fun _ r=>r (fun v _=>v n d h no))
theorem codedRight : Right := fun n a b no=>laws (fun _ r=>r (fun _ s=>s (fun v _=>v n a b no)))
theorem codedLeft : Left := fun n a b no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun v _=>v n a b no))))
theorem codedFst : Fst := fun n a no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun v _=>v n a no)))))
theorem codedSnd : Snd := fun n b no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun v _=>v n b no))))))
theorem codedSwap : Swap := fun n a b no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun _ x=>x (fun v _=>v n a b no)))))))
theorem codedImage : Image := fun n b no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun _ x=>x (fun _ v=>v n b no)))))))

theorem pairIff {a b:Prop} : P a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2
theorem exIff {f:Nat→Prop}:Ex f↔∃ x,f x := by
  constructor
  · intro h;apply Classical.byContradiction;intro no;exact h (fun k e=>no ⟨k,e⟩)
  · intro h no;obtain ⟨k,e⟩:=h;exact no k e
theorem dvdIff {d n:Nat}:Dvd d n↔d∣n := by
  constructor
  · intro h;apply Classical.byContradiction;intro no;exact h (fun k e=>no ⟨k,e.symm⟩)
  · intro h no;obtain ⟨k,e⟩:=h;exact no k e.symm

theorem memM {d n:Nat}:d∈n.divisors↔M n d := by
  constructor
  · intro h;have hh:=Nat.mem_divisors.mp h;exact bounds n d (fun no=>no hh.2 (dvdIff.mpr hh.1))
  · intro h;have hh:=pairIff.mp (active n d h);exact Nat.mem_divisors.mpr ⟨dvdIff.mp hh.2,hh.1⟩
theorem tFromNative {n a b:Nat} (hm:a∈n.divisors) (h:n/a=b):T n a b := by
  have hh:=Nat.mem_divisors.mp hm
  have e:a*b=n := h ▸ Nat.mul_div_cancel' hh.1
  exact (pairIff.mp (codedRight n a b)).2 (fun no=>no hh.2 e)
theorem nativeFromT {n a b:Nat} (h:T n a b):a∈n.divisors∧n/a=b := by
  have hm:=memM.mpr (pairIff.mp h).1
  have hp:=pairIff.mp ((pairIff.mp (codedRight n a b)).1 h)
  exact ⟨hm,by rw [←hp.2];exact Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hm)⟩

theorem memA {a b n:Nat}:(a,b)∈n.divisorsAntidiagonal↔A n a b := by
  constructor
  · intro h
    have hh:=Nat.mem_divisorsAntidiagonal.mp h
    have hm:a∈n.divisors := Nat.mem_divisors.mpr ⟨⟨b,hh.1.symm⟩,hh.2⟩
    have hq:n/a=b := by rw [←hh.1];exact Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hm)
    exact (pairIff.mp (codedRight n a b)).1 (tFromNative hm hq)
  · intro h
    have hh:=nativeFromT ((pairIff.mp (codedRight n a b)).2 h)
    have hm:=Nat.mem_divisors.mp hh.1
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hh.2 ▸ Nat.mul_div_cancel' hm.1,hm.2⟩
def embRight (n:Nat):Nat↪Nat×Nat := ⟨fun a=>(a,n/a),fun _ _ h=>congrArg Prod.fst h⟩
def embLeft (n:Nat):Nat↪Nat×Nat := ⟨fun b=>(n/b,b),fun _ _ h=>congrArg Prod.snd h⟩
theorem memMapRight (n a b:Nat): (a,b)∈n.divisors.map (embRight n)↔T n a b := by
  constructor
  · intro h;obtain ⟨d,hm,e⟩:=Finset.mem_map.mp h
    change (d,n/d)=(a,b) at e
    have ed:=congrArg Prod.fst e
    cases ed
    exact tFromNative hm (congrArg Prod.snd e)
  · intro h;have hh:=nativeFromT h
    exact Finset.mem_map.mpr ⟨a,hh.1,congrArg (fun t:Nat=>(a,t)) hh.2⟩
theorem memMapLeft (n a b:Nat): (a,b)∈n.divisors.map (embLeft n)↔T n b a := by
  constructor
  · intro h;obtain ⟨d,hm,e⟩:=Finset.mem_map.mp h
    change (n/d,d)=(a,b) at e
    have ed:=congrArg Prod.snd e
    cases ed
    exact tFromNative hm (congrArg Prod.fst e)
  · intro h;have hh:=nativeFromT h
    exact Finset.mem_map.mpr ⟨b,hh.1,congrArg (fun t:Nat=>(t,b)) hh.2⟩

abbrev RawRight := ∀ {n:Nat},n.divisors.map (embRight n)=n.divisorsAntidiagonal
abbrev RawLeft := ∀ {n:Nat},n.divisors.map (embLeft n)=n.divisorsAntidiagonal
abbrev RawFst := ∀ {n:Nat},n.divisorsAntidiagonal.image Prod.fst=n.divisors
abbrev RawSnd := ∀ {n:Nat},n.divisorsAntidiagonal.image Prod.snd=n.divisors
abbrev RawSwap := ∀ {n:Nat},n.divisorsAntidiagonal.map (Equiv.prodComm Nat Nat).toEmbedding=n.divisorsAntidiagonal
abbrev RawImage := ∀ n:Nat,n.divisors.image (fun a=>n/a)=n.divisors

theorem rawRightToCoded (h:RawRight):Right := by
  intro n a b no;apply no
  · intro e;exact memA.mp ((h (n:=n)) ▸ (memMapRight n a b).mpr e)
  · intro e;exact (memMapRight n a b).mp ((h (n:=n)).symm ▸ memA.mpr e)
theorem codedRightToRaw (h:Right):RawRight := by
  intro n;apply Finset.ext;intro x;obtain ⟨a,b⟩:=x
  have hh:=pairIff.mp (h n a b)
  exact ⟨fun e=>memA.mpr (hh.1 ((memMapRight n a b).mp e)),fun e=>(memMapRight n a b).mpr (hh.2 (memA.mp e))⟩
theorem semanticRight : RawRight↔Right := ⟨rawRightToCoded,codedRightToRaw⟩

theorem rawLeftToCoded (h:RawLeft):Left := by
  intro n a b no;apply no
  · intro e;exact memA.mp ((h (n:=n)) ▸ (memMapLeft n a b).mpr e)
  · intro e;exact (memMapLeft n a b).mp ((h (n:=n)).symm ▸ memA.mpr e)
theorem codedLeftToRaw (h:Left):RawLeft := by
  intro n;apply Finset.ext;intro x;obtain ⟨a,b⟩:=x
  have hh:=pairIff.mp (h n a b)
  exact ⟨fun e=>memA.mpr (hh.1 ((memMapLeft n a b).mp e)),fun e=>(memMapLeft n a b).mpr (hh.2 (memA.mp e))⟩
theorem semanticLeft : RawLeft↔Left := ⟨rawLeftToCoded,codedLeftToRaw⟩

theorem memFst (n a:Nat):a∈n.divisorsAntidiagonal.image Prod.fst↔Ex (fun b=>A n a b) := by
  constructor
  · intro h no;obtain ⟨⟨x,y⟩,hm,e⟩:=Finset.mem_image.mp h;cases e;exact no y (memA.mp hm)
  · intro h;obtain ⟨b,hb⟩:=exIff.mp h;exact Finset.mem_image.mpr ⟨(a,b),memA.mpr hb,rfl⟩
theorem memSnd (n b:Nat):b∈n.divisorsAntidiagonal.image Prod.snd↔Ex (fun a=>A n a b) := by
  constructor
  · intro h no;obtain ⟨⟨x,y⟩,hm,e⟩:=Finset.mem_image.mp h;cases e;exact no x (memA.mp hm)
  · intro h;obtain ⟨a,ha⟩:=exIff.mp h;exact Finset.mem_image.mpr ⟨(a,b),memA.mpr ha,rfl⟩

theorem rawFstToCoded (h:RawFst):Fst := by
  intro n a no;apply no
  · intro e;exact memM.mp ((h (n:=n)) ▸ (memFst n a).mpr e)
  · intro e;exact (memFst n a).mp ((h (n:=n)).symm ▸ memM.mpr e)
theorem codedFstToRaw (h:Fst):RawFst := by
  intro n;apply Finset.ext;intro a;have hh:=pairIff.mp (h n a)
  exact ⟨fun e=>memM.mpr (hh.1 ((memFst n a).mp e)),fun e=>(memFst n a).mpr (hh.2 (memM.mp e))⟩
theorem semanticFst : RawFst↔Fst := ⟨rawFstToCoded,codedFstToRaw⟩

theorem rawSndToCoded (h:RawSnd):Snd := by
  intro n b no;apply no
  · intro e;exact memM.mp ((h (n:=n)) ▸ (memSnd n b).mpr e)
  · intro e;exact (memSnd n b).mp ((h (n:=n)).symm ▸ memM.mpr e)
theorem codedSndToRaw (h:Snd):RawSnd := by
  intro n;apply Finset.ext;intro b;have hh:=pairIff.mp (h n b)
  exact ⟨fun e=>memM.mpr (hh.1 ((memSnd n b).mp e)),fun e=>(memSnd n b).mpr (hh.2 (memM.mp e))⟩
theorem semanticSnd : RawSnd↔Snd := ⟨rawSndToCoded,codedSndToRaw⟩

theorem memSwap (n a b:Nat):(a,b)∈n.divisorsAntidiagonal.map (Equiv.prodComm Nat Nat).toEmbedding↔A n b a := by
  constructor
  · intro h;obtain ⟨⟨x,y⟩,hm,e⟩:=Finset.mem_map.mp h;change (y,x)=(a,b) at e;cases e;exact memA.mp hm
  · intro h;exact Finset.mem_map.mpr ⟨(b,a),memA.mpr h,rfl⟩
theorem rawSwapToCoded (h:RawSwap):Swap := by
  intro n a b no;apply no
  · intro e;exact memA.mp ((h (n:=n)) ▸ (memSwap n b a).mpr e)
  · intro e;exact memA.mp ((h (n:=n)) ▸ (memSwap n a b).mpr e)
theorem codedSwapToRaw (h:Swap):RawSwap := by
  intro n;apply Finset.ext;intro x;obtain ⟨a,b⟩:=x;have hh:=pairIff.mp (h n a b)
  exact ⟨fun e=>memA.mpr (hh.2 ((memSwap n a b).mp e)),fun e=>(memSwap n a b).mpr (hh.1 (memA.mp e))⟩
theorem semanticSwap : RawSwap↔Swap := ⟨rawSwapToCoded,codedSwapToRaw⟩

theorem memImage (n b:Nat):b∈n.divisors.image (fun a=>n/a)↔Ex (fun a=>T n a b) := by
  constructor
  · intro h no;obtain ⟨a,hm,e⟩:=Finset.mem_image.mp h;exact no a (tFromNative hm e)
  · intro h;obtain ⟨a,ha⟩:=exIff.mp h;have hh:=nativeFromT ha;exact Finset.mem_image.mpr ⟨a,hh.1,hh.2⟩
theorem rawImageToCoded (h:RawImage):Image := by
  intro n b no;apply no
  · intro e;exact memM.mp ((h n) ▸ (memImage n b).mpr e)
  · intro e;exact (memImage n b).mp ((h n).symm ▸ memM.mpr e)
theorem codedImageToRaw (h:Image):RawImage := by
  intro n;apply Finset.ext;intro b;have hh:=pairIff.mp (h n b)
  exact ⟨fun e=>memM.mpr (hh.1 ((memImage n b).mp e)),fun e=>(memImage n b).mpr (hh.2 (memM.mp e))⟩
theorem semanticImage : RawImage↔Image := ⟨rawImageToCoded,codedImageToRaw⟩

#print axioms codedRight
#print axioms codedLeft
#print axioms codedFst
#print axioms codedSnd
#print axioms codedSwap
#print axioms codedImage
#print axioms semanticRight
#print axioms semanticLeft
#print axioms semanticFst
#print axioms semanticSnd
#print axioms semanticSwap
#print axioms semanticImage
end Peanlib.DivisorPairSemantic

