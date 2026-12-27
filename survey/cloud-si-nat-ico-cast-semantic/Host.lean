import Replay
import IntervalHost
namespace Peanlib.NatIcoCastCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedIntervalCloud
abbrev P (a b r v:Nat) (x:Code) := NMap Nco a b r v x
abbrev Q (a b r v:Nat) (x:Code) := nPair (CIco (natCode a) (natCode b) x) (negCongr (natCode r) x (natCode v))
abbrev Target := ∀ a b r v xp xn : Nat,
 nPair (P a b r v ⟨xp,xn⟩ → Q a b r v ⟨xp,xn⟩)
       (Q a b r v ⟨xp,xn⟩ → P a b r v ⟨xp,xn⟩)
abbrev RawTarget := ∀ (a b:Nat) {r v:Nat}, LNco a b r v = Lco (a:Int) (b:Int) (r:Int) (v:Int)
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NatIcoCastCloud.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full PA Nat cast mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NatIcoCastCloud.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem rawToCoded : RawTarget → Target := by
 intro h a b r v xp xn
 rw [pairIff]
 unfold P Q
 rw [nMapCo,cLeftIco]
 simp only [natCode_correct,h a b]
 exact ⟨id,id⟩
theorem codedToRaw : Target → RawTarget := by
 intro h a b r v
 ext x
 let cx:=encode x
 have hh : nPair (P a b r v cx → Q a b r v cx) (Q a b r v cx → P a b r v cx) := h a b r v cx.pos cx.neg
 rw [pairIff] at hh
 have pq := nMapCo a b r v cx
 have qp := cLeftIco (natCode a) (natCode b) (natCode r) (natCode v) cx
 dsimp only [cx] at pq qp
 simp only [decode_encode,natCode_correct] at pq qp
 exact ⟨fun p=>qp.mp (hh.1 (pq.mpr p)),fun q=>pq.mp (hh.2 (qp.mpr q))⟩
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.NatIcoCastCloud
