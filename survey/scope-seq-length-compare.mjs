import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeSeqLength']
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqLength\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_length_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('length_nil',`∀ {α:Type u},seqLengthCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=0`,`intro α
exact lengthNilPA ${R} α`),
c('length_cons',`∀ {α:Type u} {x:α} {s:Seq α} (h:s.Terminates),seqLengthCF (Stream'.Seq.cons x s) (consTermCF x s h)=seqLengthCF s h+1`,`intro α x s h
exact lengthConsPA ${R} x s h`),
c('terminates_cons_iff',null,`intro α x s
exact termConsIffPA ${R} x s`),
c("length_le_iff'",`∀ {α:Type u} {s:Seq α} {n:Nat},(∃ h:s.Terminates,seqLengthCF s h≤n)↔s.TerminatedAt n`,`intro α s n
exact leLengthExistsPA ${R} s n`),
c('length_le_iff',`∀ {α:Type u} {s:Seq α} {n:Nat} {h:s.Terminates},seqLengthCF s h≤n↔s.TerminatedAt n`,`intro α s n h
exact leLengthTermPA ${R} s h n`),
c("lt_length_iff'",`∀ {α:Type u} {s:Seq α} {n:Nat},(∀ h:s.Terminates,n<seqLengthCF s h)↔∃ a:α,s.get? n=some a`,`intro α s n
exact ltLengthAllPA ${R} s n`),
c('lt_length_iff',`∀ {α:Type u} {s:Seq α} {n:Nat} {h:s.Terminates},n<seqLengthCF s h↔∃ a:α,s.get? n=some a`,`intro α s n h
exact ltLengthPA ${R} s h n`),
c('not_terminates_iff',null,`intro α s
exact nonTermIffPA ${R} s`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'seq-length',host,cases,description:'Actual native Seq finite terminating length through pure first-order PA finite predicate beta table least-marker search, native Nat.find exact clean definition and terminating predicate decidability. Constructive finite earliest absent index, threshold, successor and nontermination observation laws.'})
