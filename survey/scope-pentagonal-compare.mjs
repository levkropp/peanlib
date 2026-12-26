import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopePentagonal.lean.inc')+'\n'+read('survey/ScopePentagonalOrder.lean.inc')
const cases=[
  [
    "def",
    "pentagonal_def",
    "∀ k:Int,Peanlib.ScopeListSum.cleanPentagonal k=Int.toNat (Int.ediv (Peanlib.ScopeListSum.cleanPentNumerator k) 2)",
    "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentDefValue pl ml k)"
  ],
  [
    "neg",
    "pentagonal_neg",
    "∀ k:Int,Peanlib.ScopeListSum.cleanPentagonal (-k)=Int.toNat (Int.ediv (Peanlib.ScopeListSum.cleanPentPlusNumerator k) 2)",
    "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentNegValue pl ml k)"
  ],
  [
    "cast",
    "natCast_pentagonal",
    "∀ k:Int,Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal k)=Int.ediv (Peanlib.ScopeListSum.cleanPentNumerator k) 2",
    "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentNatCastValue pl ml k)"
  ],
  [
    "double",
    "two_mul_natCast_pentagonal",
    "∀ k:Int,Int.mul 2 (Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal k))=Peanlib.ScopeListSum.cleanPentNumerator k",
    "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentDoubleValue pl ml k)"
  ],
  [
    "double_neg",
    "two_mul_natCast_pentagonal_neg",
    "∀ k:Int,Int.mul 2 (Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal (-k)))=Peanlib.ScopeListSum.cleanPentPlusNumerator k",
    "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentDoubleNegValue pl ml k)"
  ],
  [
    "injective",
    "pentagonal_injective",
    "∀ {a b:Int}, Peanlib.ScopeListSum.cleanPentagonal a=Peanlib.ScopeListSum.cleanPentagonal b → a=b",
    "\n  intro a b h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentInjectiveValue pl ml ps ms pp mp dj a b h)"
  ],
  [
    "lt_neg",
    "pentagonal_lt_pentagonal_neg",
    "∀ {k:Int},0<k→Peanlib.ScopeListSum.cleanPentagonal k<Peanlib.ScopeListSum.cleanPentagonal (-k)",
    "\n  intro k h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentLtNegValue pl ml pn k h)"
  ],
  [
    "neg_next",
    "pentagonal_neg_lt_pentagonal_add_one",
    "∀ {k:Int},0≤k→Peanlib.ScopeListSum.cleanPentagonal (-k)<Peanlib.ScopeListSum.cleanPentagonal (k+1)",
    "\n  intro k h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentNegLtNextValue pl ml pp nn k h)"
  ],
  [
    "mono",
    "pentagonal_strictMonoOn",
    "∀ {a:Int},0≤a → ∀ {b:Int},0≤b→a<b→Peanlib.ScopeListSum.cleanPentagonal a<Peanlib.ScopeListSum.cleanPentagonal b",
    "\n  intro a ha b hb h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentMonoValue pl pp ps a b ha hb h)"
  ],
  [
    "anti",
    "pentagonal_strictAntiOn",
    "∀ {a:Int},a≤0 → ∀ {b:Int},b≤0→a<b→Peanlib.ScopeListSum.cleanPentagonal b<Peanlib.ScopeListSum.cleanPentagonal a",
    "\n  intro a ha b hb h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro pl rest\n  apply rest\n  intro ml rest\n  apply rest\n  intro ps rest\n  apply rest\n  intro ms rest\n  apply rest\n  intro pp rest\n  apply rest\n  intro mp rest\n  apply rest\n  intro pn rest\n  apply rest\n  intro nn dj\n  exact bad (pentAntiValue ml mp ms a b ha hb h)"
  ],
  [
    "inj",
    "pentagonal_inj",
    "∀ {a b:Int},Peanlib.ScopeListSum.cleanPentagonal a=Peanlib.ScopeListSum.cleanPentagonal b↔a=b",
    "\n  intro a b\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro pl rest\n    apply rest\n    intro ml rest\n    apply rest\n    intro ps rest\n    apply rest\n    intro ms rest\n    apply rest\n    intro pp rest\n    apply rest\n    intro mp rest\n    apply rest\n    intro pn rest\n    apply rest\n    intro nn dj\n    exact bad (pentInjectiveValue pl ml ps ms pp mp dj a b h)\n  · intro h; exact congrArg cleanPentagonal h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_pentagonal",cohort:"pentagonal-scalar",host,cases,description:"PA positive/negative generalized pentagonal polynomial halves, quotient and parity uniqueness, strict within each sign, alternating interleaving, and disjointness; constructive native Int sign decomposition and zero-axiom order conversion."})
