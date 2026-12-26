import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')+'\n'+read('survey/ScopeLucasLehmerZMod.lean.inc')+'\n'+read('survey/ScopeLucasXProject.lean.inc')+'\n'+read('survey/ScopeLLPinnedDifference.lean.inc')+'\n'+read('survey/ScopeLucasXPolynomial.lean.inc')+'\n'+read('survey/ScopeLucasXInverse.lean.inc')
const cases=[
  [
    "omega_inv",
    "LucasLehmer.X.ω_mul_ωb",
    "∀ {q:Nat},Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXOmegaRaw q) (Peanlib.ScopeListSum.llXOmegaB q)=Peanlib.ScopeListSum.llXOne q",
    "\n  intro q\n  let : Decidable (llXMul q (llXOmegaRaw q) (llXOmegaB q)=llXOne q) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small law\n  apply bad\n  rw [llXOmegaRawEq]\n  exact llXOmegaInvValue ad mu small law q"
  ],
  [
    "omega_b_inv",
    "LucasLehmer.X.ωb_mul_ω",
    "∀ {q:Nat},Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXOmegaB q) (Peanlib.ScopeListSum.llXOmegaRaw q)=Peanlib.ScopeListSum.llXOne q",
    "\n  intro q\n  let : Decidable (llXMul q (llXOmegaB q) (llXOmegaRaw q)=llXOne q) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small law\n  apply bad\n  rw [llXOmegaRawEq]\n  exact llXOmegaBInvValue ad mu small law q"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_x_inverse",cohort:"lucas-x-inverse",host,cases,description:"PA signed quadratic pair inverse; arbitrary modulus q≥2 congruent coordinate products, exact native reduction at q=0 and q=1."})
