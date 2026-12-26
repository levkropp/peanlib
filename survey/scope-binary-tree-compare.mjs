import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Tree.Basic\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeBinaryTreeMetrics.lean.inc')
const cases=[
  [
    "leaves_nodes",
    "BinaryTree.numLeaves_eq_numNodes_succ",
    "∀ {α:Type*} (t:BinaryTree α),t.numLeaves=t.numNodes+1",
    "\n  intro α t\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (binaryMetricsValue app law t).1"
  ],
  [
    "leaves_pos",
    "BinaryTree.numLeaves_pos",
    "∀ {α:Type*} (t:BinaryTree α),0<t.numLeaves",
    "\n  intro α t\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (binaryMetricsValue app law t).2.1"
  ],
  [
    "height_nodes",
    "BinaryTree.height_le_numNodes",
    "∀ {α:Type*} (t:BinaryTree α),t.height≤t.numNodes",
    "\n  intro α t\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (binaryMetricsValue app law t).2.2"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_binary_tree",cohort:"binary-tree-metrics",host,cases,description:"PA strong induction on arbitrary finite postorder natural beta rows, with earlier child references, node/leaf recurrences and max-height branch; native arbitrary-universe BinaryTree shape witness independent of labels."})
