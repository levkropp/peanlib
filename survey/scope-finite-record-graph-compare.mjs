
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeFiniteRecordGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Prod.PProd\nimport Mathlib.Data.ULift\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeFiniteRecord\n'
const c=(source,type,intro,proof)=>['finite_record_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('PProd.mk.eta','α β p','exact pprodEta certificate p'),
c0('PProd.forall','α β p','exact pprodForall certificate p'),
c0('PProd.exists','α β p','exact pprodExists certificate p'),
c0("PProd.forall'",'α β p','exact pprodForall certificate (fun x=>p x.1 x.2)'),
c0("PProd.exists'",'α β p','exact pprodExists certificate (fun x=>p x.1 x.2)'),
c0('Function.Injective.pprod_map','α β γ δ f g hf hg p q h','exact pprodComponents certificate p q (hf (congrArg PProd.fst h)) (hg (congrArg PProd.snd h))')
]
for(const lift of ['PLift','ULift']) {
 const l=lift.toLowerCase(); const mk=lift+'.up',down=lift+'.down',eta=l+'Eta',comp=l+'Components';
 cases.push(c0(lift+'.instNonempty_mathlib','α inst',`obtain ⟨a⟩:=inst
exact ⟨${mk} a⟩`))
 cases.push(c0(lift+'.instIsEmpty','α inst',`constructor
intro x
exact inst.false x.down`))
 cases.push(c0(lift+'.up_injective','α a b h',`exact congrArg ${down} h`))
 cases.push(c0(lift+'.up_surjective','α p',`exact ⟨p.down,${eta} certificate p⟩`))
 cases.push(c0(lift+'.up_bijective','α',`exact ⟨fun _ _ h=>congrArg ${down} h,fun p=>⟨p.down,${eta} certificate p⟩⟩`))
 cases.push(c0(lift+'.up_inj','α a b',`exact ⟨fun h=>congrArg ${down} h,fun h=>${comp} certificate _ _ h⟩`))
 cases.push(c0(lift+'.down_surjective','α a',`exact ⟨${mk} a,rfl⟩`))
 cases.push(c0(lift+'.down_bijective','α',`exact ⟨fun p q h=>${comp} certificate p q h,fun a=>⟨${mk} a,rfl⟩⟩`))
 cases.push(c0(lift+'.forall','α p',`constructor
· intro h a;exact h (${mk} a)
· intro h x;exact ${eta} certificate x ▸ h x.down`))
 cases.push(c0(lift+'.exists','α p',`constructor
· rintro ⟨x,h⟩;exact ⟨x.down,(${eta} certificate x).symm ▸ h⟩
· rintro ⟨a,h⟩;exact ⟨${mk} a,h⟩`))
 cases.push(c0(lift+'.map_injective','α β f',`constructor
· intro h a b e
  exact congrArg ${down} (h (${comp} certificate (${lift}.map f (${mk} a)) (${lift}.map f (${mk} b)) e))
· intro h a b e;exact ${comp} certificate a b (h (congrArg ${down} e))`))
 cases.push(c0(lift+'.map_surjective','α β f',`constructor
· intro h b;obtain ⟨a,e⟩:=h (${mk} b);exact ⟨a.down,congrArg ${down} e⟩
· intro h b;obtain ⟨a,e⟩:=h b.down;exact ⟨${mk} a,${comp} certificate _ _ e⟩`))
 cases.push(c0(lift+'.map_bijective','α β f',`constructor
· intro h
  refine ⟨?_,?_⟩
  · intro a b e;exact congrArg ${down} (h.1 (${comp} certificate (${lift}.map f (${mk} a)) (${lift}.map f (${mk} b)) e))
  · intro b;obtain ⟨a,e⟩:=h.2 (${mk} b);exact ⟨a.down,congrArg ${down} e⟩
· intro h
  refine ⟨?_,?_⟩
  · intro a b e;exact ${comp} certificate a b (h.1 (congrArg ${down} e))
  · intro b;obtain ⟨a,e⟩:=h.2 b.down;exact ⟨${mk} a,${comp} certificate _ _ e⟩`))
}
cases.push(c0('ULift.ext','α x y h','exact uliftComponents certificate x y h'))
// Standalone lift nonempty, IsEmpty, projection-surjective/injective can be proved by the bare constructor. Exclude these where no finite graph is used; focus genuine lift cell reconstruction.
const graphCases=cases.filter(x=>!['instNonempty_mathlib','instIsEmpty','up_injective','down_surjective'].some(n=>x[1].endsWith('.'+n)))
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'finite-record-graph',sharedReceipt:'sumtag-core',host,cases:graphCases,description:'Actual native Sort-polymorphic PProd two-field and PLift/ULift one-field finite graph: arithmetic index bound and exhaustion, component equality transport, existential/universal and map reconstruction.'})
