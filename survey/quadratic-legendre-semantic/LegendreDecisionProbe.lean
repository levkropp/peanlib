import QuadraticUnitHost
open Peanlib.QuadraticHost Peanlib.QuadraticUnits Peanlib.ScopeListSum Peanlib.ZModBridge
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
#print axioms List.mem_attach
#print axioms List.mem_finRange
#print axioms List.decidableBEx
private def cleanListDecision (n:Nat) (a:Fin n.succ) : Decidable (∃ r:Fin n.succ,a=zmul n.succ r r) := by
  let l := List.finRange n.succ
  let pred : {r // r∈l} → Prop := fun r=>a=zmul n.succ r.val r.val
  let d0 : Decidable (∃ r ∈ l.attach,pred r) := @List.decidableBEx _ pred (fun i=>ZMod.decidableEq n.succ a (zmul n.succ i.val i.val)) l.attach
  let d1 : Decidable (∃ r ∈ l.attach,pred r) := @decidable_of_iff _ _ Iff.rfl d0
  let d2 : Decidable (∃ r:Fin n.succ,∃ h:r∈l,a=zmul n.succ r r) := @decidable_of_iff _ _ (by
    constructor
    · intro h;obtain ⟨r,_,e⟩:=h;exact ⟨r.val,r.property,e⟩
    · intro h; obtain ⟨r,hr,e⟩:=h;exact ⟨⟨r,hr⟩,List.mem_attach _ _,e⟩) d1
  let d3 : Decidable (∃r ∈ l,a=zmul n.succ r r) := @decidable_of_iff _ _ (by
    constructor
    · intro h;obtain ⟨r,hr,e⟩:=h;exact ⟨r,hr,e⟩
    · intro h;obtain ⟨r,hr,e⟩:=h;exact ⟨r,hr,e⟩) d2
  exact @decidable_of_iff _ _ (by
    constructor
    · intro h;obtain ⟨r,_,e⟩:=h;exact ⟨r,e⟩
    · intro h;obtain ⟨r,e⟩:=h;exact ⟨r,List.mem_finRange _,e⟩) d3
#print axioms cleanListDecision
private def rawPos (n:Nat) (a:Fin n.succ) : Decidable (∃r:Fin n.succ,a=zmul n.succ r r) :=
  @Fintype.decidableExistsFintype (Fin n.succ) (fun r=>a=zmul n.succ r r) (fun r=>ZMod.decidableEq n.succ a (zmul n.succ r r)) (Fin.fintype n.succ)
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  match Kernel.isDefEq env {} (mkConst ``rawPos) (mkConst ``cleanListDecision) with
  | .ok b => logInfo m!"raw positive finite square decider whole list defeq {b}"
  | .error e => logInfo (e.toMessageData (←getOptions))
open Peanlib.Compare
private def cleanSquareDec (p:Nat) (hp:factorPrime p) (a:ZMod p) : Decidable (cleanSquare p a) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (factorPrimeLower _ hp))
  | succ p => exact cleanListDecision p a
private def zint (n:Nat) : Int→ZMod n :=
  Nat.casesOn n id (fun m a=>if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
private def rawLegendre (p:Nat) [hp:Fact (factorPrime p)] (a:Int) : Int :=
  letI : Fact (Nat.Prime p) := ⟨hp.out⟩
  legendreSym p a
private def cleanLegendre (p:Nat) [hp:Fact (factorPrime p)] (a:Int) : Int :=
  @ite Int (zint p a=zzero p) (ZMod.decidableEq p _ _) 0 (@ite Int (cleanSquare p (zint p a)) (cleanSquareDec p hp.out (zint p a)) 1 (-1))
private def rawLegendreSucc (p:Nat) [hp:Fact (factorPrime p.succ)] (a:Int) : Int := rawLegendre p.succ a
private def cleanLegendreSucc (p:Nat) [hp:Fact (factorPrime p.succ)] (a:Int) : Int := cleanLegendre p.succ a
run_cmd liftTermElabM do
  let env ← getEnv
  for (s,t) in [( ``rawLegendre, ``cleanLegendre), (``rawLegendreSucc,``cleanLegendreSucc)] do
    match Kernel.isDefEq env {} (mkConst s) (mkConst t) with
    | .ok b => logInfo m!"whole raw character {s} kernel defeq {b}"
    | .error e => logInfo (e.toMessageData (←getOptions))
