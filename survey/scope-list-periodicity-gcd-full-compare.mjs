import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListPeriodicity']
const g=read('survey/ScopeFactorScalarGateway.lean.inc')
const gcdSupport=g.slice(0,g.indexOf('theorem nCoprimeIff',g.indexOf('theorem nGcdIff')))+'\nend Peanlib.Compare\n'
const t=read('survey/ScopeListSums.lean.inc')
const tableSupport='\nnamespace Peanlib.ScopeListSum\n'+t.slice(t.indexOf('abbrev NPair'),t.indexOf('abbrev NLe'))+t.slice(t.indexOf('abbrev modulus'),t.indexOf('theorem nLeIff'))+t.slice(t.indexOf('theorem smaller'),t.indexOf('def readNat'))+'\nend Peanlib.ScopeListSum\n'
const host=('import Mathlib.Data.List.PeriodicityLemma\nimport Mathlib.Data.List.Permutation\nimport Replay\n'+gcdSupport+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+tableSupport+read('survey/ScopeListPeriodGcdPA.lean.inc')+'\nuniverse u\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const cases=[[
  'period_gcd_full_aa682e94657e5b8d','List.HasPeriod.gcd',
  '∀ {α:Type u} {w:List α} {p q:Nat},w.HasPeriod p→w.HasPeriod q→p+q-p.gcd q≤w.length→w.HasPeriod (p.gcd q)',
  `intro α w p q hp hq hlen
  have app : AppendLaw := by
    intro a b n y no
    apply Replay.exportedNegative
    intro app _
    exact app a b n y no
  have law : PeriodFullLaw := by
    intro a b o n p q g hg hb hp hq i hi x no
    apply Replay.exportedNegative
    intro _ law
    exact law a b o n p q g hg hb hp hq i hi x no
  exact periodGcdFromPA app law p q w hp hq hlen`.replace(/^/,'\n  ')
]]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_period_gcd_full',cohort:'list-periodicity-gcd-full',sharedReceipt:'list-period-gcd-full-core',host,cases,description:'Complete first-order PA Fine–Wilf theorem on arbitrary beta-coded finite words and windows, strong Euclidean gcd subtraction induction with both boundary extension branches, combined with PA code append. Native arbitrary-carrier list equality follows constructively by decoding PA-proven numeric connectivity through Floyd–Warshall reachability, with no decidable equality on the carrier, no source theorem and no classical axiom.'})
