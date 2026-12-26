import {groupedCohort} from './scope-grouped-universe-linked-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const support='survey/fin-functions-v27/evidence/tupleidx_6c9eedff087e17f4/'
const mods=['FinTableBase','FinTupleIndex','FinTupleInsert']
const prepared=mods.map(f=>read(support+f+'.lean').replace(/^import .*$/gm,'').replace(/^#print axioms .*$/gm,'').replace(/^([ \t]*)IO\.println "kernel[^"\n]*"$/gm,'$1pure ()').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('∧',' ∧ ').replaceAll('∨',' ∨ ').replaceAll('∀','∀ ').replaceAll('∃','∃ ').replaceAll('≤',' ≤ ').replace(/<(?=[A-Za-z0-9_])/g,' < '))
const host='import Mathlib.Data.Fin.Tuple.Basic\nimport Replay\nset_option linter.unusedVariables false\n'+prepared.join('\n')+'\n'+read('survey/ScopeTupleDimCast.lean.inc')+'\nuniverse u v\nopen Peanlib.TupleDimCast\n'
const c=(source,type,proof)=>['tuple_skip_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {n:Nat} {A:Fin (n+1)→Sort u}'
const cases=[
c('Fin.append_cast_left',`∀ {A:Sort u} {n m:Nat} (xs:Fin n→A) (ys:Fin m→A) (k:Nat) (h:k=n),(appendChecked ${R} (xs ∘ castRef h) ys).val=(appendChecked ${R} xs ys).val ∘ castRef (congrArg (fun t=>t+m) h)`,`intro A n m xs ys k h
exact appendCastLeftPA ${R} xs ys k h`),
c('Fin.append_cast_right',`∀ {A:Sort u} {n m:Nat} (xs:Fin n→A) (ys:Fin m→A) (k:Nat) (h:k=m),(appendChecked ${R} xs (ys ∘ castRef h)).val=(appendChecked ${R} xs ys).val ∘ castRef (congrArg (fun t=>n+t) h)`,`intro A n m xs ys k h
exact appendCastRightPA ${R} xs ys k h`),
c('Fin.snoc_zero',`∀ {A:Sort u} (p:Fin 0→A) (x:A),(snocZeroChecked ${R} p x).val=(fun _=>x)`,`intro A p x
exact snocZeroPA ${R} p x`)
]
await groupedCohort({stage:process.argv[2],taskId:'tupleidx_6c9eedff087e17f4',cohort:'tuple-dim-cast',sharedReceiptPath:'survey/fin-functions-v27/evidence/tupleidx_6c9eedff087e17f4',host,cases,description:'Actual native finite tuple append equal-dimension cast preservation and zero-prefix snoc. Checked subtype output includes full PA left/right address partition or singleton unique index read; original whole function equality established by length equality elimination and judgmental reduction, arbitrary Sort carrier preserved without function extensionality.'})
