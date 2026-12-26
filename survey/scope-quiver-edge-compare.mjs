import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=f=>read('survey/'+f+'.lean.inc')
const cert=inc('ScopeQuiverPathCert').replace('abbrev Cert := type_of% Replay.exportedNegative',inc('ScopeQuiverPathCertType').trim())
const host='import Mathlib.Combinatorics.Quiver.Path.Vertices\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+inc('ScopeListSums')+'\n'+cert+'\n'+['ScopeQuiverPathCore','ScopeQuiverPathVertices','ScopeQuiverPathEdges','ScopeQuiverPathEdgeMap'].map(inc).join('\n')+'\nopen Quiver Peanlib.QuiverPath\nuniverse u v vF1 vF2 vF3 uF1 uF2 uF3\n'
const c=(source,type,proof)=>['quiver_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const ctx='∀ {V:Type u} [Quiver.{v} V],'
const ab=ctx+'∀ {a b:V},'
const pctx=ab+'∀ (p:Path a b),'
const fctx='∀ {V:Type uF1} [Quiver.{vF1} V] {W:Type uF2} [Quiver.{vF2} W] (F:Prefunctor V W),'
const cases=[
 c('Quiver.Path.nil_comp',pctx+'Path.nil.comp p=p','intro V Q a b p\nexact nilCompPA Replay.exportedNegative p'),
 c('Quiver.Path.comp_assoc',ctx+'∀ {a b c d:V} (p:Path a b) (q:Path b c) (r:Path c d),(p.comp q).comp r=p.comp (q.comp r)','intro V Q a b c d p q r\nexact assocCompPA Replay.exportedNegative p q r'),
 c('Quiver.Path.toList_comp',ab+'∀ (p:Path a b) {c:V} (q:Path b c),(p.comp q).toList=q.toList++p.toList','intro V Q a b p c q\nexact toListCompPA Replay.exportedNegative p q'),
 c('Quiver.Path.isChain_toList_nonempty',pctx+'p.toList.IsChain (fun x y=>Nonempty (y ⟶ x))','intro V Q a b p\nexact chainPA Replay.exportedNegative p'),
 c('Quiver.Path.isChain_cons_toList_nonempty',pctx+'(b::p.toList).IsChain (fun x y=>Nonempty (y ⟶ x))','intro V Q a b p\nexact chainConsPA Replay.exportedNegative p'),
 c('Quiver.Path.toList_injective',ctx+'∀ [∀ a b:V,Subsingleton (a ⟶ b)] (a b:V),Function.Injective (Path.toList : Path a b→List V)','intro V Q thin a b p q h\nexact toListInjPA Replay.exportedNegative p q h'),
 c('Quiver.Path.toList_inj',ab+'∀ [∀ a b:V,Subsingleton (a ⟶ b)] {p q:Path a b},p.toList=q.toList↔p=q','intro V Q a b thin p q\nexact ⟨fun h=>toListInjPA Replay.exportedNegative p q h,fun h=>congrArg Path.toList h⟩'),
 c('Prefunctor.mapPath_comp',fctx+'∀ {a b:V} (p:Path a b) {c:V} (q:Path b c),F.mapPath (p.comp q)=(F.mapPath p).comp (F.mapPath q)','intro V Q W R F a b p c q\nexact mapPathCompPA Replay.exportedNegative F p q'),
 c('Prefunctor.mapPath_id','∀ {V:Type uF1} [Quiver.{vF1} V] {a b:V} (p:Path a b),(Prefunctor.id V).mapPath p=p','intro V Q a b p\nexact mapPathIdPA Replay.exportedNegative p'),
 c('Prefunctor.mapPath_comp_apply',fctx+'∀ {U:Type uF3} [Quiver.{vF3} U] (G:Prefunctor W U) {a b:V} (p:Path a b),(F.comp G).mapPath p=G.mapPath (F.mapPath p)','intro V Q W R F U S G a b p\nexact mapPathCompApplyPA Replay.exportedNegative F G p')
]
await groupedCohort({stage:process.argv[2],taskId:'quiver_edge_0d31aae6949ba0d6',cohort:'quiver-path-edges',host,cases,description:'Full generic dependent quiver path encoded by a finite table of source vertex, destination vertex and actual dependent arrow payload. PA bounded append partition reconstructs all table indices under composition; PA length discriminators recover native path identity from finite edge rows. This drives associative composition, reversed vertices, adjacency, thin quiver recovery, and prefunctor map composition/identity. No restricted graph specialization.'})
