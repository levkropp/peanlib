import Replay
import DivScaleHost
namespace Peanlib.IntIocDivScaleCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedIntervalCloud
abbrev P (a b r x:Code) := nPair (CIoc a b x) (SDvd r x)
abbrev Q (a b r x:Code) := DivMap CIoc a b r x
abbrev Pos (r:Code) := SLt (natCode 0) r
theorem posIff (r:Code) : Pos r ↔ 0<decode r := by
 unfold Pos
 rw [sltIff,natCode_correct]
 rfl
abbrev Target := ∀ ap an bp bn rp rn xp xn : Nat, Pos ⟨rp,rn⟩ →
 nPair (P ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨xp,xn⟩ → Q ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨xp,xn⟩)
       (Q ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨xp,xn⟩ → P ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨xp,xn⟩)
abbrev RawTarget := ∀ (a b:Int) {r:Int} (hr:0<r), Ldivoc a b r = Rdivoc a b r hr
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.IntIocDivScaleCloud.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA signed divscale mismatch"
 addDecl (.thmDecl {name:=`Peanlib.IntIocDivScaleCloud.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem rawToCoded : RawTarget → Target := by
 intro h ap an bp bn rp rn xp xn hp
 rw [pairIff]
 unfold P Q
 have hr : 0<decode ⟨rp,rn⟩ := (posIff _).mp hp
 have heq := h (decode ⟨ap,an⟩) (decode ⟨bp,bn⟩) (r:=decode ⟨rp,rn⟩) hr
 rw [divLeftOc,divMapOc _ _ _ _ hr,heq]
 exact ⟨id,id⟩
theorem codedToRaw : Target → RawTarget := by
 intro h a b r hr
 ext x
 let ca:=encode a
 let cb:=encode b
 let cr:=encode r
 let cx:=encode x
 have hd:0<decode cr := by dsimp only [cr]; rw [decode_encode]; exact hr
 have hh : nPair (P ca cb cr cx→Q ca cb cr cx) (Q ca cb cr cx→P ca cb cr cx) := h ca.pos ca.neg cb.pos cb.neg cr.pos cr.neg cx.pos cx.neg ((posIff cr).mpr hd)
 rw [pairIff] at hh
 have pq := divLeftOc ca cb cr cx
 have qp := divMapOc ca cb cr cx hd
 dsimp only [ca,cb,cr,cx] at pq qp
 simp only [decode_encode] at pq
 have qp' : Q ca cb cr cx ↔ x ∈ Rdivoc a b r hr := by
   unfold Q
   simpa only [ca,cb,cr,cx,decode_encode] using qp
 exact ⟨fun p=>qp'.mp (hh.1 (pq.mpr p)),fun q=>pq.mp (hh.2 (qp'.mpr q))⟩
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.IntIocDivScaleCloud
