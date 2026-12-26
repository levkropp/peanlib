import Fermat42AuxReplay
import Fermat42AuxSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Peanlib.Fermat42Aux
open Peanlib.FermatFour Peanlib.Compare
theorem gComm (a b c:Nat) : nPair (GF a b c→GF b a c) (GF b a c→GF a b c) := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun claim _=>claim a b c no)
theorem gMul (a b c k:Nat) (hk:k≠0) : nPair (GF a b c→GF (k*a) (k*b) (nsq k*c)) (GF (k*a) (k*b) (nsq k*c)→GF a b c) := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun claim _=>claim a b c k hk no))
theorem gNonzero (a b c:Nat) (h:GF a b c) : c≠0 := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h no)))
theorem gEMin (a b c:Nat) (h:GF a b c) : EMin := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h no))))
theorem gCo (a b c:Nat) (h:GM a b c) : GC a b := by
  intro d da db
  apply Decidable.byContradiction
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>no (claim a b c h d da db))))))
theorem gMinComm (a b c:Nat) (h:GM a b c) : GM b a c := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h no))))))
theorem gEOdd (a b c:Nat) (h:GF a b c) : EOddMin := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h no)))))))
theorem gEPosOdd (a b c:Nat) (h:GF a b c) : EPosOddMin := by
  intro no
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h no))))))))
theorem gNotMin (a b c:Nat) (h:GM a b c) (ho:GO a) (hp:nle 1 c) : False := by
  
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim a b c h ho hp)))))))))
theorem gNo42 (a b c:Nat) (ha:a≠0) (hb:b≠0) (h:nq a+nq b=nsq c) : False := by
  
  exact Fermat42AuxReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ claim=>claim a b c ha hb h)))))))))
theorem noG (a b c:Nat) (h:GF a b c) : False := by
  have e := (graphMag a b c).mp h
  exact gNo42 a b c e.1 e.2.1 e.2.2
theorem noM (a b c:Nat) (h:GM a b c) : False :=
  noG a b c ((graphMag _ _ _).mpr ((graphMin _ _ _).mp h).1)
theorem comm {a b c:Int} : RF a b c↔RF b a c :=
  (rawGraph a b c).trans (((nBiIff Iff.rfl Iff.rfl).mp (gComm a.natAbs b.natAbs c.natAbs)).trans (rawGraph b a c).symm)
theorem scale {a b c k:Int} (hk:k≠0) :
    RF a b c↔RF (Int.mul k a) (Int.mul k b) (Int.mul (Int.pow k 2) c) :=
  (rawGraph a b c).trans (((nBiIff Iff.rfl Iff.rfl).mp (gMul a.natAbs b.natAbs c.natAbs k.natAbs (absNonzero k hk))).trans (absScale k a b c).symm)
theorem neZero {a b c:Int} (h:RF a b c) : c≠0 :=
  fun e=>gNonzero a.natAbs b.natAbs c.natAbs ((rawGraph a b c).mp h) (congrArg Int.natAbs e)
theorem existsMin {a b c:Int} (h:RF a b c) : ∃ x y z:Int,RM x y z := by
  apply minWitnessMag.mpr
  exact False.elim (gEMin a.natAbs b.natAbs c.natAbs ((rawGraph a b c).mp h) (fun x h1=>h1 (fun y h2=>h2 (fun z h3=>noM x y z h3))))
theorem minCoprime {a b c:Int} (h:RM a b c) : RC a b :=
  (coGraph a b).mp (gCo a.natAbs b.natAbs c.natAbs ((rawMinGraph a b c).mp h))
theorem minComm {a b c:Int} : RM a b c→RM b a c :=
  fun h=>(rawMinGraph b a c).mpr (gMinComm a.natAbs b.natAbs c.natAbs ((rawMinGraph a b c).mp h))
theorem existsOddMin {a b c:Int} (h:RF a b c) : ∃ x y z:Int,RM x y z∧RO x := by
  apply oddWitnessMag.mpr
  exact False.elim (gEOdd a.natAbs b.natAbs c.natAbs ((rawGraph a b c).mp h)
    (fun x h1=>h1 (fun y h2=>h2 (fun z h3=>noM x y z ((nAndIff Iff.rfl Iff.rfl).mp h3).1))))
theorem existsPosOddMin {a b c:Int} (h:RF a b c) : ∃ x y z:Int,RM x y z∧RO x∧0<z := by
  apply posWitnessMag.mpr
  exact False.elim (gEPosOdd a.natAbs b.natAbs c.natAbs ((rawGraph a b c).mp h)
    (fun x h1=>h1 (fun y h2=>h2 (fun z h3=>noM x y z ((nAndIff Iff.rfl Iff.rfl).mp h3).1))))
theorem notMinimal {a b c:Int} (h:RM a b c) (ho:RO a) (hp:0<c) : False :=
  gNotMin a.natAbs b.natAbs c.natAbs ((rawMinGraph a b c).mp h) ((oddGraph a).mp ho)
    ((nleIff _ _).mpr (Nat.pos_of_ne_zero (absNonzero c (nonzeroOfPos c hp))))
end Peanlib.Fermat42Aux
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`Fermat42.comm,`Peanlib.Fermat42Aux.comm),(`Fermat42.mul,`Peanlib.Fermat42Aux.scale),(`Fermat42.ne_zero,`Peanlib.Fermat42Aux.neZero),(`Fermat42.exists_minimal,`Peanlib.Fermat42Aux.existsMin),(`Fermat42.coprime_of_minimal,`Peanlib.Fermat42Aux.minCoprime),(`Fermat42.minimal_comm,`Peanlib.Fermat42Aux.minComm),(`Fermat42.exists_odd_minimal,`Peanlib.Fermat42Aux.existsOddMin),(`Fermat42.exists_pos_odd_minimal,`Peanlib.Fermat42Aux.existsPosOddMin),(`Fermat42.not_minimal,`Peanlib.Fermat42Aux.notMinimal)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
