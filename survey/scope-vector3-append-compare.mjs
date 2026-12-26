import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListOfFn','ScopeFin2Exact','ScopeVector3Exact','ScopeFin2NativeCases','ScopeVector3Append']
const host=('import Mathlib.Data.Vector3\nimport Mathlib.Data.List.OfFn\nimport Replay\n'+inc.map(n=>read('survey/'+n+'.lean.inc')).join('\n')+'\nuniverse u\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,intro,proof)=>['vector3_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : F2Cert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('Vector3.append_left','∀ {A:Type u} {m:Nat} (i:Fin2 m) (v:Vector3 A m) {n:Nat} (w:Vector3 A n),vec3NativeAppendCF v w (Fin2.left n i)=v i','A m i v n w','exact vec3AppendLeftPA cert i v w'),
c('Vector3.append_add','∀ {A:Type u} {m:Nat} (v:Vector3 A m) {n:Nat} (w:Vector3 A n) (i:Fin2 n),vec3NativeAppendCF v w (Fin2.add i m)=w i','A m v n w i','exact vec3AppendAddPA cert v w i')
]
await groupedCohort({stage:process.argv[2],taskId:'fin2_524c9bdb89f260dd',cohort:'vector3-append',sharedReceipt:'fin2-core',host,cases,description:'Actual native Vector3 append scalar indexing through finite-list conversion, certified PA Fin2 index bounds and left/offset index reads; full original arbitrary carrier and native recursive vector types, no function-extensional equality.'})
