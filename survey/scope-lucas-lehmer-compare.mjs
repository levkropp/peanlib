import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')
const cases=[
  [
    "aux",
    "LucasLehmer.norm_num_ext.sModNatAux_eq",
    "∀ q n:Nat,Peanlib.ScopeListSum.cleanLLAux (4%q) q n=Peanlib.ScopeListSum.cleanLLNat q n",
    "\n  intro q n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (llAuxEqValue app law q n)"
  ],
  [
    "tail",
    "LucasLehmer.norm_num_ext.sModNatTR_eq_sModNat",
    "∀ q n:Nat,Peanlib.ScopeListSum.cleanLLTail q n=Peanlib.ScopeListSum.cleanLLNat q n",
    "\n  intro q n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (llTailEqValue app law q n)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_lehmer_trace",cohort:"lucas-lehmer-natural",host,cases,description:"PA induction on arbitrary synchronized beta-coded Lucas-Lehmer natural modular recurrence traces, using uniqueness of each remainder incl modulus zero; full primitive and tail-recursive native algorithms kernel-defeq clean."})
