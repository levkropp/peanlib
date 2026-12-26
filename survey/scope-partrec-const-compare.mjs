import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
import {readdirSync} from 'node:fs'
const host='import Mathlib.Computability.PartrecCode\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopePartrecConst.lean.inc')+'\nopen Peanlib.PartrecConst\n'
const source='Nat.Partrec.Code.const_inj'
const cs='Nat.Partrec.Code.curry_inj'
const cases=[['partrec_const_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'∀ {n m:Nat},Nat.Partrec.Code.const n=Nat.Partrec.Code.const m→n=m','\n  intro n m e\n  exact injPA Replay.exportedNegative e'],['partrec_const_'+createHash('sha256').update(cs).digest('hex').slice(0,16),cs,'∀ {a b:Nat.Partrec.Code} {n m:Nat},Nat.Partrec.Code.curry a n=Nat.Partrec.Code.curry b m→a=b ∧ n=m','\n  intro a b n m e\n  exact curryInjPA Replay.exportedNegative e']]
const taskId=readdirSync(process.argv[2]).find(n=>n.startsWith('partrec_const_'))
await groupedCohort({stage:process.argv[2],taskId,cohort:'partrec-const',host,cases,description:'Unrestricted complete PA beta-coded recurrence for native Gödel code of constant-function syntax, totality, functionality, strictly growing tag step and all-index injection. Native finite code recursion realizes each graph, fresh full original theorem source checked.'})
