import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.NumberTheory.LucasLehmer\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeLucasLehmerNat.lean.inc')+'\n'+read('survey/ScopeLucasLehmerSigned.lean.inc')+'\n'+read('survey/ScopeLucasLehmerZMod.lean.inc')+'\n'+read('survey/ScopeLucasXProject.lean.inc')
const cases=[
  [
    "zero_fst",
    "LucasLehmer.X.zero_fst",
    "∀ {q:Nat},  (Peanlib.ScopeListSum.llXZero q).1=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q\n  let : Decidable ((llXZero q).1=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXZero q) (llZZero q) (llZZero q) rfl rfl).1"
  ],
  [
    "zero_snd",
    "LucasLehmer.X.zero_snd",
    "∀ {q:Nat},  (Peanlib.ScopeListSum.llXZero q).2=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q\n  let : Decidable ((llXZero q).2=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXZero q) (llZZero q) (llZZero q) rfl rfl).2"
  ],
  [
    "one_fst",
    "LucasLehmer.X.one_fst",
    "∀ {q:Nat},  (Peanlib.ScopeListSum.llXOne q).1=Peanlib.ScopeListSum.llZOne q",
    "\n  intro q\n  let : Decidable ((llXOne q).1=llZOne q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXOne q) (llZOne q) (llZZero q) rfl rfl).1"
  ],
  [
    "one_snd",
    "LucasLehmer.X.one_snd",
    "∀ {q:Nat},  (Peanlib.ScopeListSum.llXOne q).2=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q\n  let : Decidable ((llXOne q).2=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXOne q) (llZOne q) (llZZero q) rfl rfl).2"
  ],
  [
    "add_fst",
    "LucasLehmer.X.add_fst",
    "∀ {q:Nat}, ∀ (x y:LucasLehmer.X q), (Peanlib.ScopeListSum.llXAdd q x y).1=Peanlib.ScopeListSum.llZAdd q x.1 y.1",
    "\n  intro q x y\n  let : Decidable ((llXAdd q x y).1=llZAdd q x.1 y.1) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXAdd q x y) (llZAdd q x.1 y.1) (llZAdd q x.2 y.2) rfl rfl).1"
  ],
  [
    "add_snd",
    "LucasLehmer.X.add_snd",
    "∀ {q:Nat}, ∀ (x y:LucasLehmer.X q), (Peanlib.ScopeListSum.llXAdd q x y).2=Peanlib.ScopeListSum.llZAdd q x.2 y.2",
    "\n  intro q x y\n  let : Decidable ((llXAdd q x y).2=llZAdd q x.2 y.2) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXAdd q x y) (llZAdd q x.1 y.1) (llZAdd q x.2 y.2) rfl rfl).2"
  ],
  [
    "mul_fst",
    "LucasLehmer.X.mul_fst",
    "∀ {q:Nat}, ∀ (x y:LucasLehmer.X q), (Peanlib.ScopeListSum.llXMul q x y).1=Peanlib.ScopeListSum.llZAdd q (Peanlib.ScopeListSum.llZMul q x.1 y.1) (Peanlib.ScopeListSum.llZMul q (Peanlib.ScopeListSum.llZMul q (Peanlib.ScopeListSum.llZCast q 3) x.2) y.2)",
    "\n  intro q x y\n  let : Decidable ((llXMul q x y).1=llZAdd q (llZMul q x.1 y.1) (llZMul q (llZMul q (llZCast q 3) x.2) y.2)) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXMul q x y) (llZAdd q (llZMul q x.1 y.1) (llZMul q (llZMul q (llZCast q 3) x.2) y.2)) (llZAdd q (llZMul q x.1 y.2) (llZMul q x.2 y.1)) rfl rfl).1"
  ],
  [
    "mul_snd",
    "LucasLehmer.X.mul_snd",
    "∀ {q:Nat}, ∀ (x y:LucasLehmer.X q), (Peanlib.ScopeListSum.llXMul q x y).2=Peanlib.ScopeListSum.llZAdd q (Peanlib.ScopeListSum.llZMul q x.1 y.2) (Peanlib.ScopeListSum.llZMul q x.2 y.1)",
    "\n  intro q x y\n  let : Decidable ((llXMul q x y).2=llZAdd q (llZMul q x.1 y.2) (llZMul q x.2 y.1)) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXMul q x y) (llZAdd q (llZMul q x.1 y.1) (llZMul q (llZMul q (llZCast q 3) x.2) y.2)) (llZAdd q (llZMul q x.1 y.2) (llZMul q x.2 y.1)) rfl rfl).2"
  ],
  [
    "neg_fst",
    "LucasLehmer.X.neg_fst",
    "∀ {q:Nat}, ∀ (x:LucasLehmer.X q), (Peanlib.ScopeListSum.llXNeg q x).1=Peanlib.ScopeListSum.llZNeg q x.1",
    "\n  intro q x\n  let : Decidable ((llXNeg q x).1=llZNeg q x.1) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNeg q x) (llZNeg q x.1) (llZNeg q x.2) rfl rfl).1"
  ],
  [
    "neg_snd",
    "LucasLehmer.X.neg_snd",
    "∀ {q:Nat}, ∀ (x:LucasLehmer.X q), (Peanlib.ScopeListSum.llXNeg q x).2=Peanlib.ScopeListSum.llZNeg q x.2",
    "\n  intro q x\n  let : Decidable ((llXNeg q x).2=llZNeg q x.2) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNeg q x) (llZNeg q x.1) (llZNeg q x.2) rfl rfl).2"
  ],
  [
    "natcast_fst",
    "LucasLehmer.X.fst_natCast",
    "∀ {q:Nat}, ∀ (n:Nat), (Peanlib.ScopeListSum.llXNatCast q n).1=Peanlib.ScopeListSum.llZCast q n",
    "\n  intro q n\n  let : Decidable ((llXNatCast q n).1=llZCast q n) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNatCast q n) (llZCast q n) (llZZero q) rfl rfl).1"
  ],
  [
    "intcast_fst",
    "LucasLehmer.X.fst_intCast",
    "∀ {q:Nat}, ∀ (n:Int), (Peanlib.ScopeListSum.llXIntCast q n).1=Peanlib.ScopeListSum.llZInt q n",
    "\n  intro q n\n  let : Decidable ((llXIntCast q n).1=llZInt q n) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXIntCast q n) (llZInt q n) (llZZero q) rfl rfl).1"
  ],
  [
    "ofnat_fst",
    "LucasLehmer.X.ofNat_fst",
    "∀ {q:Nat}, ∀ (n:Nat) [n.AtLeastTwo], (Peanlib.ScopeListSum.llXNatCast q n).1=Peanlib.ScopeListSum.llZCast q n",
    "\n  intro q n _inst\n  let : Decidable ((llXNatCast q n).1=llZCast q n) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNatCast q n) (llZCast q n) (llZZero q) rfl rfl).1"
  ],
  [
    "natcast_snd",
    "LucasLehmer.X.snd_natCast",
    "∀ {q:Nat}, ∀ (n:Nat), (Peanlib.ScopeListSum.llXNatCast q n).2=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q n\n  let : Decidable ((llXNatCast q n).2=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNatCast q n) (llZCast q n) (llZZero q) rfl rfl).2"
  ],
  [
    "intcast_snd",
    "LucasLehmer.X.snd_intCast",
    "∀ {q:Nat}, ∀ (n:Int), (Peanlib.ScopeListSum.llXIntCast q n).2=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q n\n  let : Decidable ((llXIntCast q n).2=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXIntCast q n) (llZInt q n) (llZZero q) rfl rfl).2"
  ],
  [
    "ofnat_snd",
    "LucasLehmer.X.ofNat_snd",
    "∀ {q:Nat}, ∀ (n:Nat) [n.AtLeastTwo], (Peanlib.ScopeListSum.llXNatCast q n).2=Peanlib.ScopeListSum.llZZero q",
    "\n  intro q n _inst\n  let : Decidable ((llXNatCast q n).2=llZZero q) := llZDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXCoordsValue app even odd dis law q (llXNatCast q n) (llZCast q n) (llZZero q) rfl rfl).2"
  ],
  [
    "ext",
    "LucasLehmer.X.ext",
    "∀ {q:Nat} {x y:LucasLehmer.X q},x.1=y.1→x.2=y.2→x=y",
    "\n  intro q x y h1 h2\n  let : Decidable (x=y) := llXDecEq q _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro even rest\n  apply rest\n  intro odd rest\n  apply rest\n  intro dis law\n  exact bad (llXExtValue app even odd dis law q x y h1 h2)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_lucas_x_project",cohort:"lucas-x-projections",host,cases,description:"PA two-cell beta code for actual quadratic pair coordinates with independent unique projections and signed code injectivity (even/odd sign codes at zero modulus), exact constructive varying-modulus native X pair operations and projection laws."})
