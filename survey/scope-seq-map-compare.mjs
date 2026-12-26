import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqMap']
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqLength Peanlib.SeqMap\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_map_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('length_map',`∀ {α:Type u} {β:Type v} {s:Seq α} {f:α→β} (h:(mapCF f s).Terminates),seqLengthCF (mapCF f s) h=seqLengthCF s ((mapTerminatesCF f s).mp h)`,`intro α β s f h
exact lengthMapPA ${R} f s h`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'seq-map',sharedReceipt:'seq-length',host:host.replace('universe u\nopen','universe u v\nopen'),cases,description:'Native Seq.map terminating length preserved by equality of the finite least-absent-state PA search witnesses.'})
