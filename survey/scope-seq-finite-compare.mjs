import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicEndRead','ScopeSeqPrefix','ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength','ScopeSeqFinite']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const oldType=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',oldType):x}).join('\n')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqPrefix Peanlib.SeqLength Peanlib.SeqFinite\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_finite_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('length_take_of_le_length',`∀ {α:Type u} {s:Seq α} {n:Nat},(∀ h:s.Terminates,n≤seqLengthCF s h)→(s.take n).length=n`,`intro α s n H
exact takeLengthEqPA ${R} s n H`),
c('length_toList',`∀ {α:Type u} (s:Seq α) (h:s.Terminates), (seqToListCF s h).length=seqLengthCF s h`,`intro α s h
exact lengthToListPA ${R} s h`),
c('getElem?_toList',`∀ {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat), (seqToListCF s h).rotGetOpt n=s.get? n`,`intro α s h n
exact readToListPA ${R} s h n`),
c('toList_ofList',`∀ {α:Type u} (l:List α),seqToListCF (seqOfListCF (prefixCert ${R}) l) (ofListTerminatesPA (prefixCert ${R}) l)=l`,`intro α l
exact toListOfListPA ${R} l`),
c('toList_nil',`∀ {α:Type u},seqToListCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=[]`,`intro α
exact toListNilPA ${R} α`),
c('getLast?_toList',`∀ {α:Type u} (s:Seq α) (h:s.Terminates), (seqToListCF s h).getLast?=s.get? (seqLengthCF s h-1)`,`intro α s h
exact lastToListPA ${R} s h`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfinite_da49c26972aa3914',cohort:'seq-finite',host,cases,description:'Pure first-order PA finite index stability combined with least absent index search to certify native terminating Seq conversion to finite lists and finite prefix/read/last laws.'})
