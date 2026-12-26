import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')+'\n'+read('survey/ScopeLucasLehmerZMod.lean.inc')+'\n'+read('survey/ScopeLucasXProject.lean.inc')+'\n'+read('survey/ScopeLLPinnedDifference.lean.inc')+'\n'+read('survey/ScopeLucasXPolynomial.lean.inc')
const cases=[
  [
    "left",
    "LucasLehmer.X.left_distrib",
    "∀ {q:Nat} (x y z:LucasLehmer.X q),Peanlib.ScopeListSum.llXMul q x (Peanlib.ScopeListSum.llXAdd q y z)=Peanlib.ScopeListSum.llXAdd q (Peanlib.ScopeListSum.llXMul q x y) (Peanlib.ScopeListSum.llXMul q x z)",
    "\n  intro q x y z\n  let : Decidable (llXMul q x (llXAdd q y z)=llXAdd q (llXMul q x y) (llXMul q x z)) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small rest\n  apply rest\n  intro left rest\n  apply rest\n  intro right rest\n  apply rest\n  intro alpha oneAlpha\n  exact bad (llXLeftValue ad mu small left q x y z)"
  ],
  [
    "right",
    "LucasLehmer.X.right_distrib",
    "∀ {q:Nat} (x y z:LucasLehmer.X q),Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXAdd q x y) z=Peanlib.ScopeListSum.llXAdd q (Peanlib.ScopeListSum.llXMul q x z) (Peanlib.ScopeListSum.llXMul q y z)",
    "\n  intro q x y z\n  let : Decidable (llXMul q (llXAdd q x y) z=llXAdd q (llXMul q x z) (llXMul q y z)) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small rest\n  apply rest\n  intro left rest\n  apply rest\n  intro right rest\n  apply rest\n  intro alpha oneAlpha\n  exact bad (llXRightValue ad mu small right q x y z)"
  ],
  [
    "alpha",
    "LucasLehmer.X.α_sq",
    "∀ {q:Nat},Peanlib.ScopeListSum.llXPow q 2 (Peanlib.ScopeListSum.llXAlphaRaw q)=Peanlib.ScopeListSum.llXNatCast q 3",
    "\n  intro q\n  let : Decidable (llXPow q 2 (llXAlphaRaw q)=llXNatCast q 3) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small rest\n  apply rest\n  intro left rest\n  apply rest\n  intro right rest\n  apply rest\n  intro alpha oneAlpha\n  apply bad\n  rw [llXAlphaRawEq]\n  exact llXAlphaValue ad mu small alpha q"
  ],
  [
    "alpha_plus",
    "LucasLehmer.X.one_add_α_sq",
    "∀ {q:Nat},Peanlib.ScopeListSum.llXPow q 2 (Peanlib.ScopeListSum.llXAdd q (Peanlib.ScopeListSum.llXOne q) (Peanlib.ScopeListSum.llXAlphaRaw q))=Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXNatCast q 2) (Peanlib.ScopeListSum.llXOmegaRaw q)",
    "\n  intro q\n  let : Decidable (llXPow q 2 (llXAdd q (llXOne q) (llXAlphaRaw q))=llXMul q (llXNatCast q 2) (llXOmegaRaw q)) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro ad rest\n  apply rest\n  intro mu rest\n  apply rest\n  intro small rest\n  apply rest\n  intro left rest\n  apply rest\n  intro right rest\n  apply rest\n  intro alpha oneAlpha\n  apply bad\n  rw [llXAlphaRawEq,llXOmegaRawEq]\n  exact llXOneAlphaValue ad mu small oneAlpha q"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_x_polynomial",cohort:"lucas-x-polynomial",host,cases,description:"PA signed difference expansion of both quadratic-pair polynomial coordinates, exact modular reduction of products and sums, full arbitrary-modulus native polynomial realization (including modulus zero), genuine distributivity and quadratic element square laws."})
