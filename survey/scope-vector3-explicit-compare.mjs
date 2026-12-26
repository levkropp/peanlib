import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListOfFn','ScopeFin2Exact','ScopeVector3Exact','ScopeFin2NativeCases','ScopeVector3Append','ScopeVector3Explicit']
const host=('import Mathlib.Data.Vector3\nimport Mathlib.Data.List.OfFn\nimport Replay\n'+inc.map(n=>read('survey/'+n+'.lean.inc')).join('\n')+'\nuniverse u v\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(source,type,intro,proof)=>['vector3_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : F2Cert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Vector3.append_nil',`∀ {A:Type u} {n:Nat} (w:Vector3 A n),(vec3AppendChecked ${R} (Vector3.nil:Vector3 A 0) w).val=w`,'A n w','exact vec3AppendNilPA cert w'),
c('Vector3.append_cons',`∀ {A:Type u} {m n:Nat} (a:A) (v:Vector3 A m) (w:Vector3 A n),(vec3AppendChecked ${R} (Peanlib.Fin2Native.consCF a v) w).val=Peanlib.Fin2Native.consCF a (vec3AppendChecked ${R} v w).val`,'A m n a v w','exact vec3AppendConsPA cert a v w'),
c('Vector3.consElim_cons',`∀ {A:Type u} {n:Nat} {C:Vector3 A (n+1)→Sort v} {H:∀ (a:A) (t:Vector3 A n),C (Peanlib.Fin2Native.consCF a t)} {a:A} {t:Vector3 A n},H (vec3HeadCF (vec3ConsChecked ${R} a t).val) (vec3TailCF (vec3ConsChecked ${R} a t).val)=H a t`,'A n C H a t','exact vec3ConsElimComputePA cert'),
c('vectorAllP_nil',`∀ {A:Type u} (p:A→Prop),(vec3AllPChecked ${R} p (Vector3.nil:Vector3 A 0)).val=True`,'A p','exact vec3AllPNilPA cert p'),
c('vectorAllP_singleton',`∀ {A:Type u} (p:A→Prop) (a:A),(vec3AllPChecked ${R} p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val=p a`,'A p a','exact vec3AllPSinglePA cert p a')
]
await groupedCohort({stage:process.argv[2],taskId:'fin2_524c9bdb89f260dd',cohort:'vector3-explicit',sharedReceipt:'fin2-core',host,cases,description:'Actual native Vector3 constructor/recursive append and finite all-predicate explicit zero/cons cases; checked subtype outputs carry full PA finite indexed List representation/append/predicate correspondence, exact whole function or dependent eliminator equality by judgmental reduction of the clean native Fin2 matcher, not arbitrary extensionality.'})
