import Replay
import GraphBridge
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Lean.Elab.Command
namespace Peanlib.NthRootNewton
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev P (a n x:Nat):=nTrace (fun _ x=>x*a) n x
abbrev PowerTotal := ∀a n:Nat,nEx (P a n)
abbrev QuotTotal := ∀a b:Nat,nEx (nQuot a b)
abbrev Newton := ∀n a b B q h z:Nat,nle 1 b→P b n B→nQuot a B q→nQuot (q+n*b) n.succ h→P h.succ n.succ z→nle a.succ z
abbrev Weighted := ∀c b n x y:Nat,P c n.succ x→P b n y→nle (n.succ*c*y) (x+n*b*y)
abbrev FloorExists := ∀n a:Nat,nEx fun c=>nEx fun x=>nEx fun y=>nPair (P c n.succ x) (nPair (P c.succ n.succ y) (nPair (nle x a) (nle a.succ y)))
abbrev Strict := ∀c b n x y:Nat,nle c.succ b→P c n.succ x→P b n.succ y→nle x.succ y
abbrev Bundle := nPair PowerTotal (nPair QuotTotal (nPair Newton (nPair Weighted (nPair FloorExists Strict))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.NthRootNewton.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full Newton bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.NthRootNewton.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem powerTotal : PowerTotal := fun a n no=>certified (fun f _=>f a n no)
theorem newton : Newton := fun n a b B q h z hb hp hq hh hz no=>certified (fun _ r=>r (fun _ r=>r (fun f _=>f n a b B q h z hb hp hq hh hz no)))
#check @Nat.nthRoot.lt_pow_go_succ_aux

theorem exact : ∀ {n a b:Nat},b≠0→Nat.lt a (Nat.pow (Nat.succ (Nat.div (Nat.add (Nat.div a (Nat.pow b n)) (Nat.mul n b)) n.succ)) n.succ) := by
  intro n a b hb
  let B:=Nat.pow b n
  let q:=Nat.div a B
  let h:=Nat.div (Nat.add q (Nat.mul n b)) n.succ
  let z:=Nat.pow h.succ n.succ
  exact (nltIff _ _).mp (newton n a b B q h z ((nleIff _ _).mpr (Nat.pos_of_ne_zero hb))
    ((nPowerIff powerTotal _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl)
    ((nPowerIff powerTotal _ _ _).mpr rfl))
#print axioms powerTotal
#print axioms newton
#print axioms exact
end Peanlib.NthRootNewton
