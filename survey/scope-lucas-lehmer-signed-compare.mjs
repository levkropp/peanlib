import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')
const cases=[
  [
    "modulus_pos",
    "LucasLehmer.mersenne_int_pos",
    "∀ {p:Nat},p≠0→(0:Int)<Peanlib.ScopeListSum.llIntModulus p",
    "\n  intro p hp\n  let : Decidable ((0:Int)<llIntModulus p) := llIntLtDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact bad (llIntPosValue app pos p hp)"
  ],
  [
    "modulus_nezero",
    "LucasLehmer.mersenne_int_ne_zero",
    "∀ (p:Nat),p≠0→Peanlib.ScopeListSum.llIntModulus p≠0",
    "\n  intro p hp e\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact llIntNeZeroValue app pos p hp e"
  ],
  [
    "nonneg",
    "LucasLehmer.sMod_nonneg",
    "∀ (p:Nat),p≠0→∀ (i:Nat),(0:Int)≤Peanlib.ScopeListSum.cleanLLSigned p i",
    "\n  intro p hp i\n  let : Decidable ((0:Int)≤cleanLLSigned p i) := llIntLeDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact bad (llSignedNonnegValue app pos bound negBound p i hp)"
  ],
  [
    "mod",
    "LucasLehmer.sMod_mod",
    "∀ p i:Nat,Int.emod (Peanlib.ScopeListSum.cleanLLSigned p i) (Peanlib.ScopeListSum.llIntModulus p)=Peanlib.ScopeListSum.cleanLLSigned p i",
    "\n  intro p i\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact bad (llSignedModValue app pos bound negBound small p i)"
  ],
  [
    "lt",
    "LucasLehmer.sMod_lt",
    "∀ (p:Nat),p≠0→∀ (i:Nat),Peanlib.ScopeListSum.cleanLLSigned p i<Peanlib.ScopeListSum.llIntModulus p",
    "\n  intro p hp i\n  let : Decidable (cleanLLSigned p i<llIntModulus p) := llIntLtDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact bad (llSignedLtValue app pos bound negBound p i hp)"
  ],
  [
    "nat_eq_int",
    "LucasLehmer.norm_num_ext.sModNat_eq_sMod",
    "∀ p i:Nat,2≤p→Int.ofNat (Peanlib.ScopeListSum.cleanLLNat (Peanlib.ScopeListSum.llQ p) i)=Peanlib.ScopeListSum.cleanLLSigned p i",
    "\n  intro p i hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ge2 rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro negBound rest\n  apply rest\n  intro small shift\n  exact bad (llSignedNatEqValue app uniq pos ge2 bound negBound small shift p i hp)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_lehmer_signed",cohort:"lucas-lehmer-signed",host,cases,description:"PA powers by finite coded recurrence, Mersenne modulus positive and at least two, signed Euclidean residue bounds and invariance, exact shift by modulus and synchronized natural/signed Lucas-Lehmer finite recurrence traces."})
