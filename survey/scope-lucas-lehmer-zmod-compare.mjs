import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')+'\n'+read('survey/ScopeLucasLehmerZMod.lean.inc')+'\n'+read('survey/ScopeLucasLehmerTest.lean.inc')
const cases=[
  [
    "zmod_plain",
    "LucasLehmer.sZMod_eq_s",
    "∀ p i:Nat,Peanlib.ScopeListSum.cleanLLZMod (p+2) i=Peanlib.ScopeListSum.llZInt (Peanlib.ScopeListSum.llQ (p+2)) (Peanlib.ScopeListSum.cleanLLPlain i)",
    "\n  intro p i\n  let : Decidable (cleanLLZMod (p+2) i=llZInt (llQ (p+2)) (cleanLLPlain i)) := llZDecEq _ _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small rest\n  apply rest\n  intro shift rest\n  apply rest\n  intro red rest\n  apply rest\n  intro sqr rest\n  apply rest\n  intro plain rest\n  apply rest\n  intro ge3 rem\n  exact bad (llZModEqPlainValue app uniq small red plain rem ge3 (p+2) i (Nat.le_add_left 2 p))\n"
  ],
  [
    "zmod_signed",
    "LucasLehmer.sZMod_eq_sMod",
    "∀ p i:Nat,Peanlib.ScopeListSum.cleanLLZMod p i=Peanlib.ScopeListSum.llZInt (Peanlib.ScopeListSum.llQ p) (Peanlib.ScopeListSum.cleanLLSigned p i)",
    "\n  intro p i\n  let : Decidable (cleanLLZMod p i=llZInt (llQ p) (cleanLLSigned p i)) := llZDecEq _ _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small rest\n  apply rest\n  intro shift rest\n  apply rest\n  intro red rest\n  apply rest\n  intro sqr rest\n  apply rest\n  intro plain rest\n  apply rest\n  intro ge3 rem\n  exact bad (llZModEqSignedValue app uniq pos ge2 bound negBound small shift red ge3 p i)\n"
  ],
  [
    "residue_zero",
    "LucasLehmer.residue_eq_zero_iff_sMod_eq_zero",
    "∀ p:Nat,1<p→(Peanlib.ScopeListSum.cleanLLResidue p=Peanlib.ScopeListSum.llZZero (Peanlib.ScopeListSum.llQ p)↔Peanlib.ScopeListSum.cleanLLSigned p (p-2)=0)",
    "\n  intro p hp\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro uniq rest\n    apply rest\n    intro pos rest\n    apply rest\n    intro ge2 rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro negBound rest\n    apply rest\n    intro small rest\n    apply rest\n    intro shift rest\n    apply rest\n    intro red rest\n    apply rest\n    intro sqr rest\n    apply rest\n    intro plain rest\n    apply rest\n    intro ge3 rem\n    exact bad ((llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mp h)\n  · intro h\n    let : Decidable (cleanLLResidue p=llZZero (llQ p)) := llZDecEq _ _ _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro uniq rest\n    apply rest\n    intro pos rest\n    apply rest\n    intro ge2 rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro negBound rest\n    apply rest\n    intro small rest\n    apply rest\n    intro shift rest\n    apply rest\n    intro red rest\n    apply rest\n    intro sqr rest\n    apply rest\n    intro plain rest\n    apply rest\n    intro ge3 rem\n    exact bad ((llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mpr h)\n"
  ],
  [
    "test_true",
    "LucasLehmer.norm_num_ext.testTrueHelper",
    "∀ p:Nat,Nat.blt 1 p=true→Peanlib.ScopeListSum.cleanLLTail (Peanlib.ScopeListSum.llQ p) (p-2)=0→Peanlib.ScopeListSum.cleanLLTest p",
    "\n  intro p hp h\n  let : Decidable (cleanLLTest p) := llZDecEq _ _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small rest\n  apply rest\n  intro shift rest\n  apply rest\n  intro red rest\n  apply rest\n  intro sqr rest\n  apply rest\n  intro plain rest\n  apply rest\n  intro ge3 rem\n  exact bad (llTestTrueValue app uniq pos ge2 bound negBound small shift red ge3 p hp h)\n"
  ],
  [
    "test_false",
    "LucasLehmer.norm_num_ext.testFalseHelper",
    "∀ p:Nat,Nat.blt 1 p=true→Nat.ble 1 (Peanlib.ScopeListSum.cleanLLTail (Peanlib.ScopeListSum.llQ p) (p-2))=true→(Peanlib.ScopeListSum.cleanLLTest p→False)",
    "\n  intro p hp h test\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small rest\n  apply rest\n  intro shift rest\n  apply rest\n  intro red rest\n  apply rest\n  intro sqr rest\n  apply rest\n  intro plain rest\n  apply rest\n  intro ge3 rem\n  exact llTestFalseValue app uniq pos ge2 bound negBound small shift red ge3 p hp h test\n"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_lehmer_zmod",cohort:"lucas-lehmer-zmod",host,cases,description:"PA natural/signed/unreduced modular Lucas-Lehmer synchronized beta traces, residue congruence for squared recurrence and addition, and exact actual varying-modulus ZMod data representation including 0 and 1; finite residue zero-test soundness."})
