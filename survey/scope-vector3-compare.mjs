import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListOfFn','ScopeFin2Exact','ScopeVector3Exact']
const host=('import Mathlib.Data.Vector3\nimport Mathlib.Data.List.OfFn\nimport Replay\n'+inc.map(n=>read('survey/'+n+'.lean.inc')).join('\n')+'\nuniverse u\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,intro,proof)=>['vector3_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : F2Cert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('Vector3.cons_fz','∀ {α:Type u} {n:Nat} (a:α) (v:Vector3 α n),vec3ConsCF a v Fin2.fz=a','α n a v','exact vec3ConsZeroPA cert a v'),
c('Vector3.cons_fs','∀ {α:Type u} {n:Nat} (a:α) (v:Vector3 α n) (i:Fin2 n),vec3ConsCF a v (Fin2.fs i)=v i','α n a v i','exact vec3ConsSuccPA cert a v i'),
c('vectorAllP_cons','∀ {α:Type u} {n:Nat} (p:α→Prop) (a:α) (v:Vector3 α n),vec3AllPCF p (vec3ConsCF a v)↔p a ∧ vec3AllPCF p v','α n p a v','exact vec3AllPConsPA cert p a v'),
c('vectorAllP_iff_forall','∀ {α:Type u} {n:Nat} (p:α→Prop) (v:Vector3 α n),vec3AllPCF p v↔∀ i:Fin2 n,p (v i)','α n p v','exact vec3AllPPointPA cert p v'),
c('VectorAllP.imp','∀ {α:Type u} {n:Nat} {p q:α→Prop},(∀ x,p x→q x)→∀ {v:Vector3 α n},vec3AllPCF p v→vec3AllPCF q v','α n p q h v hp','exact vec3AllPImpPA cert h hp')
]
await groupedCohort({stage:process.argv[2],taskId:'fin2_524c9bdb89f260dd',cohort:'vector3-point',sharedReceipt:'fin2-core',host,cases,description:'Actual Vector3 constructor point reads and full native curried all-predicate, with kernel-defeq normalized finite list view constructed through certified PA Fin2 bounds and conversion. No arbitrary vector function-extensional equality claimed.'})
