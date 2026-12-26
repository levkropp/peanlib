import {groupedCohort} from './scope-grouped-universe-linked-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const support='survey/fin-functions-v32/evidence/tupleidx_6c9eedff087e17f4/'
const mods=['FinTableBase','FinTupleIndex','FinTupleInsert','FinTupleCons','FinTuplePartitions','FinTupleInjective','FinTupleSnocInjective']
const prepared=mods.map(f=>read(support+f+'.lean').replace(/^import .*$/gm,'').replace(/^#print axioms .*$/gm,'').replace(/^([ \t]*)IO\.println "kernel[^"\n]*"$/gm,'$1pure ()').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('∧',' ∧ ').replaceAll('∨',' ∨ ').replaceAll('∀','∀ ').replaceAll('∃','∃ ').replaceAll('≤',' ≤ ').replace(/<(?=[A-Za-z0-9_])/g,' < '))
const host='import Mathlib.Data.Fin.Tuple.Embedding\nimport Replay\nset_option linter.unusedVariables false\n'+prepared.join('\n')+'\n'+read('survey/ScopeFinEmbeddingExact.lean.inc')+'\nuniverse u v\nopen Peanlib.FinEmbeddingExact\n'
const c=(source,type,proof)=>['tuple_skip_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {A:Type u} {n:Nat}'
const E='∀ {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a)'
const cases=[
c('Fin.Embedding.coe_tail',T+` (x:Fin (n+1)↪A),(tailEmbCF ${R} x).toFun=(fun i:Fin n=>x i.succ)`,`intro A n x
exact coeTailPA ${R} x`),
c('Fin.Embedding.coe_cons',E+`,(consEmbCF ${R} x h).toFun=Peanlib.FinTupleCons.consCF a x`,`intro A n x a h
exact coeConsPA ${R} x h`),
c('Fin.Embedding.tail_cons',E+`,tailEmbCF ${R} (consEmbCF ${R} x h)=x`,`intro A n x a h
exact tailConsPA ${R} x h`),
c('Fin.Embedding.coe_snoc',E+`,(snocEmbCF ${R} x h).toFun=Fin.snoc (α:=fun _=>A) x a`,`intro A n x a h
exact coeSnocPA ${R} x h`),
c('Fin.Embedding.coe_append',`∀ {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y),(appendEmbCF ${R} h).toFun=Peanlib.FinTupleIndex.appendCF x y`,`intro A m n x y h
exact coeAppendPA ${R} h`),
c('Function.Embedding.embFinTwo_apply_zero',`∀ {A:Type u} {a b:A} (h:a≠b),twoEmbCF ${R} h finZero=a`,`intro A a b h
exact twoZeroPA ${R} h`),
c('Function.Embedding.embFinTwo_apply_one',`∀ {A:Type u} {a b:A} (h:a≠b),twoEmbCF ${R} h finOne=b`,`intro A a b h
exact twoOnePA ${R} h`)
]
await groupedCohort({stage:process.argv[2],taskId:'tupleidx_6c9eedff087e17f4',cohort:'fin-embedding',sharedReceiptPath:'survey/fin-functions-v27/evidence/tupleidx_6c9eedff087e17f4',host,cases,description:'Actual native finite tuple embeddings: PA bounded successor, constructor and append index-partition injectivity, no added carrier equality decision; original finite range nonmembership/disjointness explicitly interpreted as finite indexed conditions. Native structure proof fields erase by proof irrelevance for whole source coercions and tail recovery. Two-element embedding finite index classifier independently binds original scalar observations.'})
