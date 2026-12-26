import QuadraticUnitHost
namespace Peanlib.LegendreGateway
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def zint (n:Nat) : Int→ZMod n :=
  Nat.casesOn n id (fun m a=>if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
private theorem squareBounded (p:Nat) (hp:0<p) (a:ZMod p) : (∃ b:Nat,b≤p∧a=zmul p (zcast p b) (zcast p b)) ↔ cleanSquare p a := by
  constructor
  · intro h;obtain ⟨b,_,e⟩:=h;exact ⟨zcast p b,e⟩
  · intro h;obtain ⟨b,e⟩:=h
    have en:=viaVal p hp b
    exact ⟨b.val,Nat.le_of_lt (posVal b hp),e.trans ((congrArg (fun z=>zmul p z b) en.symm).trans (congrArg (zmul p (zcast p b.val)) en.symm))⟩
def squareDecision (p:Nat) (hp:0<p) (a:ZMod p) : Decidable (cleanSquare p a) :=
  @decidable_of_iff _ _ (squareBounded p hp a) (boundedDec (fun b=>a=zmul p (zcast p b) (zcast p b)) (fun b=> ZMod.decidableEq p _ _) p)
def cleanLegendre (p:Nat) (hp:factorPrime p) (a:Int) : Int :=
  let r:=zint p a
  @ite Int (r=zzero p) (ZMod.decidableEq p _ _) 0 (@ite Int (cleanSquare p r) (squareDecision p (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p hp)) r) 1 (-1))
theorem semantic_character (p:Nat) [hp:Fact (factorPrime p)] (a:Int) : cleanLegendre p hp.out a = @legendreSym p ⟨hp.out⟩ a := by
  letI : Fact (Nat.Prime p) := ⟨hp.out⟩
  change (if zint p a=zzero p then (0:Int) else @ite Int (cleanSquare p (zint p a)) (squareDecision p _ _) 1 (-1)) = @legendreSym p ⟨hp.out⟩ a
  rw [legendreSym]
  change (if zint p a=zzero p then (0:Int) else @ite Int (cleanSquare p (zint p a)) (squareDecision p _ _) 1 (-1)) = quadraticCharFun (ZMod p) (a:ZMod p)
  rw [quadraticCharFun]
  by_cases hz:zint p a=zzero p
  · rw [if_pos hz,if_pos (show (a:ZMod p)=0 from hz)]
  · rw [if_neg hz,if_neg (show (a:ZMod p)≠0 from hz)]
    by_cases hs:cleanSquare p (zint p a)
    · rw [if_pos hs,if_pos (show IsSquare (a:ZMod p) from hs)]
    · rw [if_neg hs,if_neg (show ¬ IsSquare (a:ZMod p) from hs)]
end Peanlib.LegendreGateway
#print axioms Peanlib.LegendreGateway.cleanLegendre
#print axioms Peanlib.LegendreGateway.semantic_character
