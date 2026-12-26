import GaussianNormReplay
import GaussianNormSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianNorm
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedMagnitude Peanlib.IntXgcd Peanlib.ZModInt
abbrev pp (x:G) := (encode x.norm).pos
abbrev nn (x:G) := (encode x.norm).neg
abbrev ZG (x:G) := nPair (nr x=0) (ni x=0)
abbrev PZero (x:G) := nPair (pp x=0→ZG x) (ZG x→pp x=0)
abbrev PPos (x:G) := nPair (nle 1 (pp x)→¬ZG x) (¬ZG x→nle 1 (pp x))
theorem full (x:G) : nPair (nn x=0) (nPair (pp x=sqsum (nr x) (ni x)) (nPair (PZero x) (PPos x))) :=
  GaussianNormReplay.exportedNegative (nr x) (ni x) (pp x) (nn x) (normGraph x)
theorem graphNeg (x:G) : nn x=0 :=
  Stable.take (fun bad=>full x (fun hn _=>bad hn))
theorem graphMag (x:G) : pp x=sqsum (nr x) (ni x) :=
  Stable.take (fun bad=>full x (fun _ h=>h (fun hm _=>bad hm)))
theorem zeroGraphIff (x:G) : ZG x ↔ nr x=0∧ni x=0 := nAndIff Iff.rfl Iff.rfl
theorem graphZero (x:G) : pp x=0↔nr x=0∧ni x=0 := by
  constructor
  · intro h
    apply (zeroGraphIff x).mp
    intro k
    exact full x (fun _ h2=>h2 (fun _ h3=>h3 (fun h4 _=>h4 (fun f _=>f h k))))
  · intro h
    exact Stable.take (fun bad=>full x (fun _ h2=>h2 (fun _ h3=>h3 (fun h4 _=>h4 (fun _ f=>bad (f ((zeroGraphIff x).mpr h)))))))
theorem graphPos (x:G) : 0<pp x↔¬(nr x=0∧ni x=0) := by
  constructor
  · intro h hz
    exact full x (fun _ h2=>h2 (fun _ h3=>h3 (fun _ h4=>h4 (fun f _=>f ((nltIff 0 _).mpr h) ((zeroGraphIff x).mpr hz)))))
  · intro h
    apply (nltIff 0 _).mp
    intro k
    exact full x (fun _ h2=>h2 (fun _ h3=>h3 (fun _ h4=>h4 (fun _ f=>f (fun g=>h ((zeroGraphIff x).mp g)) k))))
theorem normNonneg (x:G) : 0≤x.norm := by
  rw [ofNatCode (graphNeg x)]
  exact (intNatLeCF 0 _).mpr (Nat.zero_le _)
theorem normZero {x:G} : x.norm=0↔x=0 := by
  have e:=ofNatCode (graphNeg x)
  constructor
  · intro h
    exact (zeroMagnitude x).mp ((graphZero x).mp (Int.ofNat.inj (e.symm.trans h)))
  · intro h
    exact e.trans (congrArg Int.ofNat ((graphZero x).mpr ((zeroMagnitude x).mpr h)))
theorem normPos {x:G} : 0<x.norm↔x≠0 :=
  (posCode _ (graphNeg x)).trans ((graphPos x).trans ⟨fun h e=>h ((zeroMagnitude x).mpr e),fun h e=>h ((zeroMagnitude x).mp e)⟩)
theorem normAbs (x:G) : Int.ofNat x.norm.natAbs=x.norm := by
  have e:=ofNatCode (graphNeg x)
  rw [e]
  rfl
theorem normMagnitude (x:G) : x.norm.natAbs=nr x*nr x+ni x*ni x := by
  have e := (congrArg Int.natAbs (decode_encode x.norm)).symm.trans (natAbs_correct (encode x.norm) (encode_normal _))
  exact e.trans ((congrArg (pp x+·) (graphNeg x)).trans ((Nat.add_zero _).trans (graphMag x)))
end Peanlib.GaussianNorm
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`GaussianInt.norm_nonneg,`Peanlib.GaussianNorm.normNonneg),(`GaussianInt.norm_eq_zero,`Peanlib.GaussianNorm.normZero),(`GaussianInt.norm_pos,`Peanlib.GaussianNorm.normPos),(`GaussianInt.abs_natCast_norm,`Peanlib.GaussianNorm.normAbs),(`GaussianInt.natAbs_norm_eq,`Peanlib.GaussianNorm.normMagnitude)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
