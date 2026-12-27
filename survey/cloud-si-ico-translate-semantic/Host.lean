import Replay
import IntervalHost
namespace Peanlib.IntIcoCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedIntervalCloud
abbrev P (a b r v x:Code) := nPair (CIco a b x) (negCongr r x v)
abbrev Q (a b r v x:Code) := CMap CIco a b r v x
abbrev Target := ∀ ap an bp bn rp rn vp vn xp xn : Nat,
  nPair (P ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨vp,vn⟩ ⟨xp,xn⟩ → Q ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨vp,vn⟩ ⟨xp,xn⟩)
    (Q ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨vp,vn⟩ ⟨xp,xn⟩ → P ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨vp,vn⟩ ⟨xp,xn⟩)
abbrev RawTarget := ∀ (a b:Int) {r:Int} (v:Int), Lco a b r v = Rco a b r v
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.IntIcoCloud.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA signed interval mismatch"
 addDecl (.thmDecl {name:=`Peanlib.IntIcoCloud.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem rawToCoded : RawTarget → Target := by
 intro h ap an bp bn rp rn vp vn xp xn
 rw [pairIff]
 unfold P Q
 have eq := h (decode ⟨ap,an⟩) (decode ⟨bp,bn⟩) (r:=decode ⟨rp,rn⟩) (decode ⟨vp,vn⟩)
 rw [cLeftIco,cMapIco,eq]
 exact ⟨id,id⟩
theorem codedToRaw : Target → RawTarget := by
 intro h a b r v
 ext x
 let ca:=encode a
 let cb:=encode b
 let cr:=encode r
 let cv:=encode v
 let cx:=encode x
 have hh: nPair (P ca cb cr cv cx → Q ca cb cr cv cx) (Q ca cb cr cv cx → P ca cb cr cv cx) := h ca.pos ca.neg cb.pos cb.neg cr.pos cr.neg cv.pos cv.neg cx.pos cx.neg
 rw [pairIff] at hh
 have pq := cLeftIco ca cb cr cv cx
 have qp := cMapIco ca cb cr cv cx
 dsimp [ca,cb,cr,cv,cx] at pq qp
 simp only [decode_encode] at pq qp
 exact ⟨fun p=>qp.mp (hh.1 (pq.mpr p)),fun q=>pq.mp (hh.2 (qp.mpr q))⟩
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.IntIcoCloud
