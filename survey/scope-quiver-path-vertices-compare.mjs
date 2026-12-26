import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=f=>read('survey/'+f+'.lean.inc')
const host='import Mathlib.Combinatorics.Quiver.Path.Vertices\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+['ScopeListSums','ScopeQuiverPathCert','ScopeQuiverPathCore','ScopeQuiverPathVertices'].map(inc).join('\n')+'\nopen Quiver Peanlib.QuiverPath\nuniverse u v\n'
const prefix='Quiver.Path.'
const c=(source,type,proof)=>['quiver_'+createHash('sha256').update(prefix+source).digest('hex').slice(0,16),prefix+source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const ctx='∀ {V:Type u} [Quiver.{v} V],'
const ab=ctx+'∀ {a b:V},'
const abc=ctx+'∀ {a b c:V},'
const pctx=ab+'∀ (p:Path a b),'
const cases=[
 c('vertices_length',pctx+'p.vertices.length=p.length+1','intro V Q a b p\nexact verticesLen Replay.exportedNegative p'),
 c('length_vertices_pos',pctx+'0<p.vertices.length','intro V Q a b p\nexact verticesPos Replay.exportedNegative p'),
 c('vertices_ne_nil',pctx+'p.vertices≠[]','intro V Q a b p\nexact verticesNonNil Replay.exportedNegative p'),
 c('start_mem_vertices',pctx+'a∈p.vertices','intro V Q a b p\nexact startMemPA Replay.exportedNegative p'),
 c('end_mem_vertices',pctx+'b∈p.vertices','intro V Q a b p\nexact endMemPA Replay.exportedNegative p'),
 c('vertices_head?',pctx+'p.vertices.head?=some a','intro V Q a b p\nexact headOptPA Replay.exportedNegative p'),
 c('vertices_head_eq',pctx+'∀ (h:p.vertices≠[]),p.vertices.head h=a','intro V Q a b p h\nexact headPA Replay.exportedNegative p h'),
 c('getElem_vertices_zero',pctx+'p.vertices.get ⟨0,verticesPos Replay.exportedNegative p⟩=a','intro V Q a b p\nexact getZeroPA Replay.exportedNegative p _'),
 c('vertices_getLast',pctx+'∀ (h:p.vertices≠[]),p.vertices.getLast h=b','intro V Q a b p h\nexact getLastPA Replay.exportedNegative p h'),
 c('dropLast_append_end_eq',pctx+'p.vertices.dropLast++[b]=p.vertices','intro V Q a b p\nexact dropLastPA Replay.exportedNegative p'),
 c('vertices_comp',abc+'∀ (p:Path a b) (q:Path b c),(p.comp q).vertices=p.vertices.dropLast++q.vertices','intro V Q a b c p q\nexact verticesComp Replay.exportedNegative p q'),
 c('vertices_comp_get_length_eq',abc+'∀ (p1:Path a c) (p2:Path c b) (h:p1.length<(p1.comp p2).vertices.length),(p1.comp p2).vertices.get ⟨p1.length,h⟩=c','intro V Q a b c p1 p2 h\nexact compVertexAt Replay.exportedNegative p1 p2 h'),
 c('exists_eq_comp_and_length_eq_of_lt_length',pctx+'∀ (n:Nat) (hn:n<p.vertices.length),∃ (d:V) (p1:Path a d) (p2:Path d b),p=p1.comp p2∧p1.length=n∧d=p.vertices.get ⟨n,hn⟩','intro V Q a b p n hn\nexact splitAtVertex Replay.exportedNegative p n hn'),
 c('exists_eq_comp_of_mem_vertices',pctx+'∀ {d:V},d∈p.vertices→∃ (p1:Path a d) (p2:Path d b),p=p1.comp p2','intro V Q a b p d h\nexact splitAtMem Replay.exportedNegative p h'),
 c('mem_vertices_cons',abc+'∀ (p:Path a b) (e:b ⟶ c) {x:V},x∈(p.cons e).vertices↔x∈p.vertices∨x=c','intro V Q a b c p e x\nexact memVerticesCons Replay.exportedNegative p e')
]
await groupedCohort({stage:process.argv[2],taskId:'quiver_path_da142f24f0ce0aa5',cohort:'quiver-path-vertices',sharedReceipt:'quiver-path-core',host,cases,description:'Complete dependent finite path vertex list observations and decomposition. PA successor length increments and endpoint bound drive native indexed first/last vertex read, composition dropLast and midpoint coordinate. PA bounded cut converts every actual in-range or member vertex to full generic path factorization. All original path/edge/universe parameters retained.'})
