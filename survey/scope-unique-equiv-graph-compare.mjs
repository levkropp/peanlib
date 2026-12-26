
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeProdEquivGraph','ScopeOptionResidualGraph','ScopeSumEquivGraph','ScopeUniqueEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Logic.Equiv.Prod\nimport Mathlib.Logic.Equiv.Sum\nimport Mathlib.Logic.Equiv.Option\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeProdEquiv Peanlib.ScopeSumEquiv Peanlib.ScopeUniqueEquiv\n'
const c=(source,type,intro,proof)=>['unique_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const C='Replay.exportedNegative',P=`prodUniqueCF ${C} α β`,Q=`uniqueProdCF ${C} β α`,S=`sigmaUniqueCF ${C} α β`,U=`uniqueSigmaCF ${C} β`,G=`prodCongrCF ${C}`,V=`quadSwapCF ${C}`,W=`pairSwapCF ${C}`
const cases=[
c('Equiv.prodUnique_apply',`∀ {α:Type u} {β:Type v} [Unique β] (p:α×β),(${P}).toFun p=p.1`,'α β inst p',`exact forwardViaInversePA (${P}) p p.1 ((${P}).left_inv p)`),
c('Equiv.prodUnique_symm_apply',`∀ {α:Type u} {β:Type v} [Unique β] (a:α),(${P}).invFun a=(a,default)`,'α β inst a',`exact inverseViaForwardPA (${P}) (a,default) a rfl`),
c('Equiv.uniqueProd_apply',`∀ {α:Type u} {β:Type v} [Unique β] (p:β×α),(${Q}).toFun p=p.2`,'α β inst p',`exact forwardViaInversePA (${Q}) p p.2 ((${Q}).left_inv p)`),
c('Equiv.uniqueProd_symm_apply',`∀ {α:Type u} {β:Type v} [Unique β] (b:α),(${Q}).invFun b=(default,b)`,'α β inst b',`exact inverseViaForwardPA (${Q}) (default,b) b rfl`),
c('Equiv.sigmaUnique_apply',`∀ {α:Type v} {β:α→Type u} [∀ a,Unique (β a)] (p:Sigma β),(${S}).toFun p=p.1`,'α β inst p',`exact forwardViaInversePA (${S}) p p.1 ((${S}).left_inv p)`),
c('Equiv.sigmaUnique_symm_apply',`∀ {α:Type v} {β:α→Type u} [∀ a,Unique (β a)] (a:α),(${S}).invFun a=Sigma.mk a default`,'α β inst a',`exact inverseViaForwardPA (${S}) (Sigma.mk a default) a rfl`),
c('Equiv.uniqueSigma_apply',`∀ {α:Type v} {β:α→Type u} [Unique α] (p:Sigma β),(${U}).toFun p=(Unique.eq_default _).rec p.2`,'α β inst p',`exact forwardViaInversePA (${U}) p ((Unique.eq_default _).rec p.2) ((${U}).left_inv p)`),
c('Equiv.uniqueSigma_symm_apply',`∀ {α:Type v} {β:α→Type u} [Unique α] (b:β default),(${U}).invFun b=Sigma.mk default b`,'α β inst b',`exact inverseViaForwardPA (${U}) (Sigma.mk default b) b rfl`),
c('Equiv.prodComm_apply',`∀ {α:Type u} {β:Type v} (p:α×β),(${W} α β).toFun p=p.swap`,'α β p',`exact forwardViaInversePA (${W} α β) p p.swap ((${W} α β).left_inv p)`),
c('Equiv.prodCongr_symm',`∀ {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (e:α≃β) (f:γ≃δ),(${G} e f).symm=${G} e.symm f.symm`,'α β γ δ e f','rfl'),
c('Equiv.prodComm_symm',`∀ (α:Type u) (β:Type v),(${W} α β).symm=${W} β α`,'α β','rfl'),
c('Equiv.prodProdProdComm_symm',`∀ (α:Type u) (β:Type v) (γ:Type w) (δ:Type z),(${V} α β γ δ).symm=${V} α γ β δ`,'α β γ δ','rfl')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'unique-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Native product, dependent sigma unique factor elimination, product swap and four-cell interchange: PA pair-field reconstruction and validated inverse equivalence structures, actual source projections and symmetry.'})
