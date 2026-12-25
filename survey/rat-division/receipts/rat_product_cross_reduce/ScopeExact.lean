import RatDivisionBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatDivisionScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge

theorem div_def : ∀ (q r : Rat), rdiv Replay.arithmetic q r=divSigned (Int.mul q.num (Int.ofNat r.den)) (Int.mul (Int.ofNat q.den) r.num) := by
  intro q r
  exact
    rdivFormula Replay.arithmetic q r

theorem intCast_div_eq_divInt : ∀ (n d : Int), rdiv Replay.arithmetic (rint n) (rint d)=divSigned n d := by
  intro n d
  exact
    rdivInt Replay.arithmetic n d

theorem natCast_div_eq_divInt : ∀ (n d : Nat), rdiv Replay.arithmetic (rnat n) (rnat d)=divSigned (Int.ofNat n) (Int.ofNat d) := by
  intro n d
  exact
    rdivInt Replay.arithmetic (Int.ofNat n) (Int.ofNat d)

theorem num_div_eq_of_coprime : ∀ {a b : Int} (hb0 : 0<b) (h : Nat.Coprime a.natAbs b.natAbs), (rdiv Replay.arithmetic (rint a) (rint b)).num=a := by
  intro a b hb0 h
  exact
    (divReduced Replay.arithmetic a b hb0 h).1

theorem den_div_eq_of_coprime : ∀ {a b : Int} (hb0 : 0<b) (h : Nat.Coprime a.natAbs b.natAbs), Int.ofNat (rdiv Replay.arithmetic (rint a) (rint b)).den=b := by
  intro a b hb0 h
  exact
    (divReduced Replay.arithmetic a b hb0 h).2

theorem div_int_inj : ∀ {a b c d : Int} (hb0 : 0<b) (hd0 : 0<d) (h1 : Nat.Coprime a.natAbs b.natAbs) (h2 : Nat.Coprime c.natAbs d.natAbs) (h : rdiv Replay.arithmetic (rint a) (rint b)=rdiv Replay.arithmetic (rint c) (rint d)), a=c ∧ b=d := by
  intro a b c d hb0 hd0 h1 h2 h
  exact
    by
      have e := divReduced Replay.arithmetic a b hb0 h1
      have f := divReduced Replay.arithmetic c d hd0 h2
      exact ⟨e.1.symm.trans ((congrArg Rat.num h).trans f.1),e.2.symm.trans ((congrArg (fun z : Rat => Int.ofNat z.den) h).trans f.2)⟩

theorem exists_eq_mul_div_num_and_eq_mul_div_den : ∀ (n : Int) {d : Int} (d_ne_zero : d≠0), ∃ c : Int, n=Int.mul c (rdiv Replay.arithmetic (rint n) (rint d)).num ∧ d=Int.mul c (Int.ofNat (rdiv Replay.arithmetic (rint n) (rint d)).den) := by
  intro n d d_ne_zero
  exact
    by
      rw [rdivInt Replay.arithmetic]
      exact divScale n d d_ne_zero

theorem den_div_intCast_eq_one_iff : ∀ (m n : Int) (hn : n≠0), (rdiv Replay.arithmetic (rint m) (rint n)).den=1 ↔ idvd n m := by
  intro m n hn
  exact
    by
      rw [rdivInt Replay.arithmetic]
      exact divDenOneIff m n hn

theorem den_div_natCast_eq_one_iff : ∀ (m n : Nat) (hn : n≠0), (rdiv Replay.arithmetic (rnat m) (rnat n)).den=1 ↔ n∣m := by
  intro m n hn
  exact
    by
      have h : (Int.ofNat n)≠0 := fun e => hn (Int.ofNat.inj e)
      have e := rdivInt Replay.arithmetic (Int.ofNat m) (Int.ofNat n)
      exact ⟨fun z => (Peanlib.Compare.dvdIff n m).mp (intDvdToAbs ((divDenOneIff (Int.ofNat m) (Int.ofNat n) h).mp ((congrArg Rat.den e).symm.trans z))),fun z => (congrArg Rat.den e).trans ((divDenOneIff (Int.ofNat m) (Int.ofNat n) h).mpr (absDvdToInt ((Peanlib.Compare.dvdIff n m).mpr z)))⟩

end Peanlib.RatDivisionScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.div_def', ``Peanlib.RatDivisionScope.div_def), (``Rat.intCast_div_eq_divInt, ``Peanlib.RatDivisionScope.intCast_div_eq_divInt), (``Rat.natCast_div_eq_divInt, ``Peanlib.RatDivisionScope.natCast_div_eq_divInt), (``Rat.num_div_eq_of_coprime, ``Peanlib.RatDivisionScope.num_div_eq_of_coprime), (``Rat.den_div_eq_of_coprime, ``Peanlib.RatDivisionScope.den_div_eq_of_coprime), (``Rat.div_int_inj, ``Peanlib.RatDivisionScope.div_int_inj), (``Rat.exists_eq_mul_div_num_and_eq_mul_div_den, ``Peanlib.RatDivisionScope.exists_eq_mul_div_num_and_eq_mul_div_den), (``Rat.den_div_intCast_eq_one_iff, ``Peanlib.RatDivisionScope.den_div_intCast_eq_one_iff), (``Rat.den_div_natCast_eq_one_iff, ``Peanlib.RatDivisionScope.den_div_natCast_eq_one_iff)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
    logInfo m!"PA exact source type zero axioms: {source}"
