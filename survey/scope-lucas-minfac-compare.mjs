import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')+'\n'+read('survey/ScopeLucasLehmerZMod.lean.inc')+'\n'+read('survey/ScopeLucasXProject.lean.inc')+'\n'+read('survey/ScopeLucasMinFacSupport.lean.inc')+'\n'+read('survey/ScopeLucasMinQ.lean.inc')
const cases=[
  [
    "q_big",
    "LucasLehmer.two_lt_q",
    "∀ p:Nat,2<Peanlib.ScopeListSum.llMinQ (p+2)",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro search rest\n  apply rest\n  intro big _\n  exact bad (llMinQGtValue app search big p)"
  ],
  [
    "mersenne_zero",
    "LucasLehmer.mersenne_coe_X",
    "∀ p:Nat,Peanlib.ScopeListSum.llXNatCast (Peanlib.ScopeListSum.llMinQ p) (Peanlib.ScopeListSum.llQ p)=Peanlib.ScopeListSum.llXZero (Peanlib.ScopeListSum.llMinQ p)",
    "\n  intro p\n  let : Decidable (llXNatCast (llMinQ p) (llQ p)=llXZero (llMinQ p)) := llXDecEq _ _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro _ rest\n  apply rest\n  intro search rest\n  apply rest\n  intro _ rem\n  exact bad (llMinXZeroValue search rem p)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_minfac",cohort:"lucas-minfac",host,cases,description:"PA odd Mersenne power graph, actual least-factor relation including zero/one conventions, bounded trial search and residue graph; exact PNat underlying Nat and quadratic pair embedding."})
