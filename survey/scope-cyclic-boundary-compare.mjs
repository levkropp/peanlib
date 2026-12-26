import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const dir='survey/fin-functions-v97/evidence/cyclicmod_62ed60a3789c6345/'
const mods=['FinTableBase','FinFindClean','FinPredicateSupport','FinCountClean','FinSumClean','ListUnitShape','NatRangeExact','NatRangeSubperm','ReplicateExact','TakeBoundaryExact','ListLengthExact','LastBoundaryExact','CycleNextExact','FinTupleRepeat','CycleModExact']
const imports=new Set(['Replay'])
const bodies=[]
for(const n of mods){const s=read(dir+n+'.lean');for(const [,m] of s.matchAll(/^import ([A-Za-z0-9_.]+)/gm))if(!mods.includes(m))imports.add(m);bodies.push(s.split(/^#print axioms/m)[0].replace(/^import .*\n/gm,''))}
const host=[...imports].map(m=>'import '+m).join('\n')+'\nset_option maxHeartbeats 10000000\nset_option linter.unusedVariables false\nset_option linter.unusedTactic false\nset_option linter.style.haveILetI false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+bodies.join('\n').replace(/([<≤])(?=[A-Za-z])/g,'$1 ')+'\n'+read('survey/ScopeCycleBoundary.lean.inc')+'\nopen Peanlib.CycleBoundary Peanlib.CycleModExact\nuniverse u\n'
const c=(name,type,proof)=>{const source='List.'+name;return ['cycbound_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]}
const ctx='∀ {α:Type u} [DecidableEq α],'
const cases=[
 c('nextOr_nil',ctx+'∀ (x d:α),List.nextOr [] x d=d','intro α inst x d\nexact defaultNilPA Replay.exportedNegative x d'),
 c('nextOr_singleton',ctx+'∀ (x y d:α),List.nextOr [y] x d=d','intro α inst x y d\nexact defaultSinglePA Replay.exportedNegative x y d'),
 c('nextOr_self_cons_cons',ctx+'∀ (l:List α) (x y d:α),List.nextOr (x::y::l) x d=y','intro α inst l x y d\nexact firstPairPA Replay.exportedNegative l x y d'),
 c('nextOr_cons_of_ne',ctx+'∀ (l:List α) (y x d:α),x≠y→List.nextOr (y::l) x d=List.nextOr l x d','intro α inst l y x d h\nexact nextOrConsNePA Replay.exportedNegative l y x d h'),
 c('next_singleton',ctx+'∀ (x y:α) (h:x∈[y]),List.next [y] x h=y','intro α inst x y h\nexact nextSinglePA Replay.exportedNegative x y h'),
 c('prev_singleton',ctx+'∀ (x y:α) (h:x∈[y]),prevCF [y] x h=y','intro α inst x y h\nexact prevSinglePA Replay.exportedNegative x y h')
]
await groupedCohort({stage:process.argv[2],taskId:'cyclicmod_62ed60a3789c6345',cohort:'cyclic-boundary',host,cases,description:'Boundary rules of the entire original finite first-hit cyclic index evaluator. Actual PA bounded first-match/default and modular remainder witnesses from cyclicmod certificate certify nil/singleton default, first pair and unequal-head index shift. Singleton native next and prev are both exact modulus-one wrap projections. Original full native functions and membership binders retained.'})
