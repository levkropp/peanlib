import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const support='survey/fin-functions-v27/evidence/tupleidx_6c9eedff087e17f4/'
const mods=['FinTableBase','FinTupleIndex','FinTupleInsert']
const prepared=mods.map(f=>read(support+f+'.lean').replace(/^import .*$/gm,'').replace(/^#print axioms .*$/gm,'').replace(/^([ \t]*)IO\.println "kernel[^"\n]*"$/gm,'$1pure ()').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('∧',' ∧ ').replaceAll('∨',' ∨ ').replaceAll('∀','∀ ').replaceAll('∃','∃ ').replaceAll('≤',' ≤ ').replace(/<(?=[A-Za-z0-9_])/g,' < '))
const host='import Mathlib.Data.Fin.Tuple.Basic\nimport Replay\nset_option linter.unusedVariables false\n'+prepared.join('\n')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeTupleSkip.lean.inc')+'\n'+read('survey/ScopeTupleCompose.lean.inc')+'\nuniverse u v\nopen Peanlib.TupleSkip Peanlib.FinTupleCons\n'
const c=(source,type,proof)=>['tuple_skip_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {n:Nat} {A:Fin (n+1)→Sort u}'
const cases=[
c('Fin.init_def',T+` {q:∀ i,A i},initCodeCF ${R} (fun k=>q k)=(fun k:Fin n=>q k.castSucc)`,`intro n A q
exact initDefPA ${R}`),
c('Fin.comp_tail',`∀ {n:Nat} {A:Sort u} {B:Sort v} (g:A→B) (q:Fin (n+1)→A),g ∘ tailCF ${R} q=tailCF ${R} (g ∘ q)`,`intro n A B g q
exact compTailPA ${R} g q`),
c('Fin.comp_init',`∀ {n:Nat} {A:Sort u} {B:Sort v} (g:A→B) (q:Fin (n+1)→A),g ∘ initCodeCF ${R} q=initCodeCF ${R} (g ∘ q)`,`intro n A B g q
exact compInitPA ${R} g q`),
c('Fin.tail_init_eq_init_tail',`∀ {n:Nat} {A:Sort u} (q:Fin (n+2)→A),tailCF ${R} (initCodeCF ${R} q)=initCodeCF ${R} (tailCF ${R} q)`,`intro n A q
exact tailInitPA ${R} q`)
]
await groupedCohort({stage:process.argv[2],taskId:'tuple_skip_b864f37058a3262f',cohort:'tuple-compose',sharedReceipt:'tuple-skip',host,cases,description:'Actual native finite dependent tuple initial/tail index composition and arbitrary supplied scalar function composition. PA-certified natural successor and cast bound witnesses drive whole clean index functions, with genuine structure eta/proof irrelevance kernel equality rather than function extensionality.'})
