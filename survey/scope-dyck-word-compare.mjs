import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')
const cases=[
  [
    "dichotomy",
    "DyckStep.dichotomy",
    "∀ s:DyckStep,s=DyckStep.U∨s=DyckStep.D",
    "\n  intro s\n  let : Decidable (s=DyckStep.U∨s=DyckStep.D) := @instDecidableOr _ _ (dyckStepDecEq s DyckStep.U) (dyckStepDecEq s DyckStep.D)\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckStepDichotomy bit s)"
  ],
  [
    "head",
    "DyckWord.head_eq_U",
    "∀ (p:DyckWord) (h:p.toList≠[]),p.toList.head h=DyckStep.U",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckHeadValue app head p h)"
  ],
  [
    "last",
    "DyckWord.getLast_eq_D",
    "∀ (p:DyckWord) (h:p.toList≠[]),p.toList.getLast h=DyckStep.D",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckLastValue app last p h)"
  ],
  [
    "semieq",
    "DyckWord.semilength_eq_count_D",
    "∀ p:DyckWord,p.semilength=p.toList.count DyckStep.D",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckEqualValue app equal p)"
  ],
  [
    "length",
    "DyckWord.two_mul_semilength_eq_length",
    "∀ p:DyckWord,2*p.semilength=p.toList.length",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckLengthValue app length p)"
  ],
  [
    "zero",
    "DyckWord.semilength_zero",
    "Peanlib.ScopeListSum.cleanDyckZero.semilength=0",
    "\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckSemiZeroValue app length)"
  ],
  [
    "nil",
    "DyckWord.toList_eq_nil",
    "∀ {p:DyckWord},p.toList=[]↔p=Peanlib.ScopeListSum.cleanDyckZero",
    "\n  intro p\n  constructor\n  · intro h\n    let : Decidable (p=cleanDyckZero) := dyckEqDec p cleanDyckZero\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro length rest\n    apply rest\n    intro equal rest\n    apply rest\n    intro head rest\n    apply rest\n    intro last bit\n    exact bad ((dyckNilValue app length p).mp h)\n  · intro h; cases h; rfl"
  ],
  [
    "ne_nil",
    "DyckWord.toList_ne_nil",
    "∀ {p:DyckWord},p.toList≠[]↔p≠Peanlib.ScopeListSum.cleanDyckZero",
    "\n  intro p\n  constructor\n  · intro h e\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro length rest\n    apply rest\n    intro equal rest\n    apply rest\n    intro head rest\n    apply rest\n    intro last bit\n    exact h ((dyckNilValue app length p).mpr e)\n  · intro h e\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro length rest\n    apply rest\n    intro equal rest\n    apply rest\n    intro head rest\n    apply rest\n    intro last bit\n    exact h ((dyckNilValue app length p).mp e)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_word",cohort:"dyck-word",host,cases,description:"PA binary word beta cells and synchronized up/down prefix counts; balance/first and last bit constraints and exact semilength-double-length identity. Stock native zero-axiom DyckWord structure and constructive list coding; one shared immutable PA receipt."})
