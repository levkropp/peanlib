import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorInsert.lean.inc')
const cases=[
  [
    "insertIdx_val",
    "List.Vector.insertIdx_val",
    "∀ {α:Type u} {n:Nat} {a:α} {i:Fin (n+1)} {v:List.Vector α n},(Peanlib.ScopeListSum.vecInsert a i v).val=v.val.insertIdx i.val a",
    "\n  intro α n a i v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecInsertListPA len outside a i v"
  ],
  [
    "eraseIdx_val",
    "List.Vector.eraseIdx_val",
    "∀ {α:Type u} {n:Nat} {i:Fin n} {v:List.Vector α n},(Peanlib.ScopeListSum.vecErase i v).val=v.val.eraseIdx i.val",
    "\n  intro α n i v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecEraseListPA len outside i v"
  ],
  [
    "eraseIdx_insertIdx_self",
    "List.Vector.eraseIdx_insertIdx_self",
    "∀ {α:Type u} {n:Nat} {a:α} {v:List.Vector α n} {i:Fin (n+1)},Peanlib.ScopeListSum.vecErase i (Peanlib.ScopeListSum.vecInsert a i v)=v",
    "\n  intro α n a v i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecEraseInsertSelfPA len outside a v i"
  ],
  [
    "eraseIdx_insertIdx_other",
    "List.Vector.eraseIdx_insertIdx'",
    "∀ {α:Type u} {n:Nat} {a:α} {v:List.Vector α (n+1)} {i:Fin (n+1)} {j:Fin (n+2)},Peanlib.ScopeListSum.vecErase (j.succAbove i) (Peanlib.ScopeListSum.vecInsert a j v)=Peanlib.ScopeListSum.vecInsert a (Peanlib.ScopeListSum.vecPredAbove i j) (Peanlib.ScopeListSum.vecErase i v)",
    "\n  intro α n a v i j\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecEraseInsertApartPA len outside a v i j"
  ],
  [
    "insertIdx_comm",
    "List.Vector.insertIdx_comm",
    "∀ {α:Type u} {n:Nat} (a b:α) (i j:Fin (n+1)),i≤j→∀ v:List.Vector α n,Peanlib.ScopeListSum.vecInsert b j.succ (Peanlib.ScopeListSum.vecInsert a i v)=Peanlib.ScopeListSum.vecInsert a i.castSucc (Peanlib.ScopeListSum.vecInsert b j v)",
    "\n  intro α n a b i j h v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecInsertCommPA len outside a b i j h v"
  ],
  [
    "zero_subsingleton",
    "List.Vector.zero_subsingleton",
    "∀ {α:Type u},Subsingleton (List.Vector α 0)",
    "\n  intro α\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecZeroSubsingleton outside"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-insert",sharedReceipt:"list-vector-indexes",host,cases,description:"PA vector finite domain/length and actual insertion/erasure offset correspondence, including normalized predecessor branch with original Fin.predAbove typed assignment."})
