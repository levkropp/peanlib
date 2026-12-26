import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Sort\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorInsert.lean.inc')+'\n'+read('survey/ScopeListSortInsert.lean.inc')+'\n'+read('survey/ScopeListSortMore.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc')+'\n'+read('survey/ScopeListSortIndex.lean.inc')+'\n'+read('survey/ScopeListSortIndexMore.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "LE_iff_mono",
    "List.sortedLE_iff_monotone_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l↔(∀ i j:Fin l.length,i.val≤j.val → l.get i≤l.get j)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortLEPairPA shift unshift zero strict l).trans (sortLEPairPA shift unshift zero strict l).symm"
  ],
  [
    "LE_mono_get",
    "List.SortedLE.monotone_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l → (∀ i j:Fin l.length,i.val≤j.val → l.get i≤l.get j)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortLEPairPA shift unshift zero strict l).mpr ((sortLEPairPA shift unshift zero strict l).mp h)"
  ],
  [
    "LE_iff_pair",
    "List.sortedLE_iff_pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l↔List.Pairwise (·≤·) l",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortLEPairPA shift unshift zero strict l"
  ],
  [
    "LE_pairwise",
    "List.SortedLE.pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l → List.Pairwise (·≤·) l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortLEPairPA shift unshift zero strict l).mp h"
  ],
  [
    "LE_of_pairwise",
    "List.Pairwise.sortedLE",
    "∀ {α:Type u} {l:List α} [Preorder α],List.Pairwise (·≤·) l → Peanlib.ScopeListSum.sortLECF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortLEPairPA shift unshift zero strict l).mpr h"
  ],
  [
    "LE_iff_elem",
    "List.sortedLE_iff_getElem_le_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l↔(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i≤j → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩)",
    "\n  intro α l inst\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortLEGetElemPA strict l"
  ],
  [
    "LE_elem",
    "List.SortedLE.getElem_le_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l → (∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i≤j → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩)",
    "\n  intro α l inst h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  intro i j hi hj hij\n  exact (sortLEGetElemPA strict l).mp h (i:=i) (j:=j) (hi:=hi) (hj:=hj) hij"
  ],
  [
    "LE_of_elem",
    "List.sortedLE_of_getElem_le_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i≤j → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩) → Peanlib.ScopeListSum.sortLECF l",
    "\n  intro α l inst h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortLEGetElemPA strict l).mpr h"
  ],
  [
    "GE_iff_mono",
    "List.sortedGE_iff_antitone_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l↔(∀ i j:Fin l.length,i.val≤j.val → l.get j≤l.get i)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortGEPairPA shift unshift zero strict l).trans (sortGEPairPA shift unshift zero strict l).symm"
  ],
  [
    "GE_mono_get",
    "List.SortedGE.antitone_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l → (∀ i j:Fin l.length,i.val≤j.val → l.get j≤l.get i)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortGEPairPA shift unshift zero strict l).mpr ((sortGEPairPA shift unshift zero strict l).mp h)"
  ],
  [
    "GE_iff_pair",
    "List.sortedGE_iff_pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l↔List.Pairwise (·≥·) l",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortGEPairPA shift unshift zero strict l"
  ],
  [
    "GE_pairwise",
    "List.SortedGE.pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l → List.Pairwise (·≥·) l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortGEPairPA shift unshift zero strict l).mp h"
  ],
  [
    "GE_of_pairwise",
    "List.Pairwise.sortedGE",
    "∀ {α:Type u} {l:List α} [Preorder α],List.Pairwise (·≥·) l → Peanlib.ScopeListSum.sortGECF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortGEPairPA shift unshift zero strict l).mpr h"
  ],
  [
    "GE_iff_elem",
    "List.sortedGE_iff_getElem_ge_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l↔(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j≤i → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩)",
    "\n  intro α l inst\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortGEGetElemPA strict l"
  ],
  [
    "GE_elem",
    "List.SortedGE.getElem_ge_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l → (∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j≤i → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩)",
    "\n  intro α l inst h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  intro i j hi hj hij\n  exact (sortGEGetElemPA strict l).mp h (i:=i) (j:=j) (hi:=hi) (hj:=hj) hij"
  ],
  [
    "GE_of_elem",
    "List.sortedGE_of_getElem_ge_getElem_of_le",
    "∀ {α:Type u} {l:List α} [Preorder α],(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j≤i → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩) → Peanlib.ScopeListSum.sortGECF l",
    "\n  intro α l inst h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact (sortGEGetElemPA strict l).mpr h"
  ],
  [
    "LT_iff_mono",
    "List.sortedLT_iff_strictMono_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l↔(∀ i j:Fin l.length,i.val<j.val → l.get i<l.get j)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortLTPairPA shift unshift zero l).trans (sortLTPairPA shift unshift zero l).symm"
  ],
  [
    "LT_mono_get",
    "List.SortedLT.strictMono_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → (∀ i j:Fin l.length,i.val<j.val → l.get i<l.get j)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortLTPairPA shift unshift zero l).mpr ((sortLTPairPA shift unshift zero l).mp h)"
  ],
  [
    "LT_iff_pair",
    "List.sortedLT_iff_pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l↔List.Pairwise (·<·) l",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortLTPairPA shift unshift zero l"
  ],
  [
    "LT_pairwise",
    "List.SortedLT.pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → List.Pairwise (·<·) l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortLTPairPA shift unshift zero l).mp h"
  ],
  [
    "LT_of_pairwise",
    "List.Pairwise.sortedLT",
    "∀ {α:Type u} {l:List α} [Preorder α],List.Pairwise (·<·) l → Peanlib.ScopeListSum.sortLTCF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortLTPairPA shift unshift zero l).mpr h"
  ],
  [
    "LT_iff_elem",
    "List.sortedLT_iff_getElem_lt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l↔(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i<j → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortLTGetElemPA shift unshift zero l"
  ],
  [
    "LT_elem",
    "List.SortedLT.getElem_lt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → (∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i<j → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  intro i j hi hj hij\n  exact (sortLTGetElemPA shift unshift zero l).mp h (i:=i) (j:=j) (hi:=hi) (hj:=hj) hij"
  ],
  [
    "LT_of_elem",
    "List.sortedLT_of_getElem_lt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i<j → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩) → Peanlib.ScopeListSum.sortLTCF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortLTGetElemPA shift unshift zero l).mpr h"
  ],
  [
    "GT_iff_mono",
    "List.sortedGT_iff_strictAnti_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l↔(∀ i j:Fin l.length,i.val<j.val → l.get j<l.get i)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortGTPairPA shift unshift zero l).trans (sortGTPairPA shift unshift zero l).symm"
  ],
  [
    "GT_mono_get",
    "List.SortedGT.strictAnti_get",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → (∀ i j:Fin l.length,i.val<j.val → l.get j<l.get i)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortGTPairPA shift unshift zero l).mpr ((sortGTPairPA shift unshift zero l).mp h)"
  ],
  [
    "GT_iff_pair",
    "List.sortedGT_iff_pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l↔List.Pairwise (·>·) l",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortGTPairPA shift unshift zero l"
  ],
  [
    "GT_pairwise",
    "List.SortedGT.pairwise",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → List.Pairwise (·>·) l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortGTPairPA shift unshift zero l).mp h"
  ],
  [
    "GT_of_pairwise",
    "List.Pairwise.sortedGT",
    "∀ {α:Type u} {l:List α} [Preorder α],List.Pairwise (·>·) l → Peanlib.ScopeListSum.sortGTCF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortGTPairPA shift unshift zero l).mpr h"
  ],
  [
    "GT_iff_elem",
    "List.sortedGT_iff_getElem_gt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l↔(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j<i → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩)",
    "\n  intro α l inst\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortGTGetElemPA shift unshift zero l"
  ],
  [
    "GT_elem",
    "List.SortedGT.getElem_gt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → (∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j<i → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩)",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  intro i j hi hj hij\n  exact (sortGTGetElemPA shift unshift zero l).mp h (i:=i) (j:=j) (hi:=hi) (hj:=hj) hij"
  ],
  [
    "GT_of_elem",
    "List.sortedGT_of_getElem_gt_getElem_of_lt",
    "∀ {α:Type u} {l:List α} [Preorder α],(∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j<i → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩) → Peanlib.ScopeListSum.sortGTCF l",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (sortGTGetElemPA shift unshift zero l).mpr h"
  ],
  [
    "LT_weak",
    "List.SortedLT.sortedLE",
    "∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLTCF l → Peanlib.ScopeListSum.sortLECF l",
    "\n  intro α inst l h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortLTWeakPA strict l h"
  ],
  [
    "LT_nodup",
    "List.SortedLT.nodup",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → l.Nodup",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortLTNodupPA shift unshift zero l h"
  ],
  [
    "GT_weak",
    "List.SortedGT.sortedGE",
    "∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF l → Peanlib.ScopeListSum.sortGECF l",
    "\n  intro α inst l h\n  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n  exact sortGTWeakPA strict l h"
  ],
  [
    "GT_nodup",
    "List.SortedGT.nodup",
    "∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → l.Nodup",
    "\n  intro α l inst h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortGTNodupPA shift unshift zero l h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-sort-index-order",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native actual List.SortedLE/GE/LT/GT normalize to explicit bounded finite index predicates; PA certifies strict/weak successor order, index bounds and finite Pairwise equivalences, aliases and no-duplicates at full original theorem types."})
