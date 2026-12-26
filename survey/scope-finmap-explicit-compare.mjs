import {groupedCohort} from './scope-grouped-universe-linked-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const core='survey/fin-functions-v43/evidence/counterase_204a8d4b8f8dc99e'
const support='survey/fin-functions-v88/evidence/counterase_204a8d4b8f8dc99e/'
const mods=['FinTableBase','FinTableSupport','FinFindClean','FinPredicateSupport','FinCountClean','FinSumClean','NatCountPA','FinDecision','NatCountExtra','ListBoolCount','ListEraseIndex','ListNodupCount','ListDedupCount','ListCountErase','ListSigmaLookup','ListSigmaKeyNodup','AListExact','AListUnionExact']
const src=mods.map(f=>read(support+f+'.lean')),imports=[...new Set(src.flatMap(s=>[...s.matchAll(/^import Mathlib[^\r\n]*$/gm)].map(x=>x[0])))];const host='import Replay\nimport Mathlib.Data.Finmap\n'+imports.join('\n')+'\n'+src.map(s=>s.replace(/^import .*$/gm,'').replace(/^#print axioms .*$/gm,'').replace(/^([ \t]*)IO\.println "kernel[^"\n]*"$/gm,'$1pure ()').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('∧',' ∧ ').replaceAll('∨',' ∨ ').replaceAll('∀','∀ ').replaceAll('∃','∃ ').replaceAll('≤',' ≤ ').replace(/<(?=[A-Za-z0-9_])/g,' < ')).join('\n')+'\n'+read('survey/ScopeFinmapExplicit.lean.inc')+'\nuniverse u v\nopen Peanlib.FinmapExplicit\n'
const c=(source,type,proof)=>['finmap_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {K:Type u} {V:K→Type v} [DecidableEq K]'
const cases=[
c('Finmap.lookup_empty',T+' (a:K),List.dlookup (β:=V) a []=none',`intro K V inst a
exact lookupEmptyPA ${R} a`),
c('Finmap.lookup_singleton_eq',T+' {a:K} {b:V a},List.dlookup a [Sigma.mk a b]=some b',`intro K V inst a b
exact lookupSingletonPA ${R} a b`),
c('Finmap.dlookup_list_toFinmap',T+' (a:K) (s:List (Sigma V)),List.dlookup a s.dedupKeys=List.dlookup a s',`intro K V inst a s
exact Peanlib.AListUnionExact.dedupLookup ${R} a s`)
]
await groupedCohort({stage:process.argv[2],taskId:'counterase_204a8d4b8f8dc99e',cohort:'finmap-explicit',sharedReceiptPath:core,host,cases,description:'Actual Finmap lookup on explicit list representatives: choice-free kernel normalization eliminates native Part/quotient lift for constructed finite maps, checked PA key-count zero/singleton/lookup preservation under duplicate-key erasure used in full scalar source proofs. Arbitrary dependent key/value types and original DecidableEq assumptions retained.'})
