
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeProdEquivGraph','ScopeOptionResidualGraph','ScopeSumEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Logic.Equiv.Prod\nimport Mathlib.Logic.Equiv.Sum\nimport Mathlib.Logic.Equiv.Option\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeProdEquiv Peanlib.ScopeSumEquiv\n'
const c=(source,type,intro,proof)=>['sum_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const C='Replay.exportedNegative'
const cases=[]
for(const [n,binder,input,output] of [
 ['Equiv.sumAssoc_apply_inl_inl','(a:α)','Sum.inl (Sum.inl a)','Sum.inl a'],
 ['Equiv.sumAssoc_apply_inl_inr','(b:β)','Sum.inl (Sum.inr b)','Sum.inr (Sum.inl b)'],
 ['Equiv.sumAssoc_apply_inr','(g:γ)','Sum.inr g','Sum.inr (Sum.inr g)'],
 ['Equiv.sumAssoc_symm_apply_inl','(a:α)','Sum.inl (Sum.inl a)','Sum.inl a'],
 ['Equiv.sumAssoc_symm_apply_inr_inl','(b:β)','Sum.inl (Sum.inr b)','Sum.inr (Sum.inl b)'],
 ['Equiv.sumAssoc_symm_apply_inr_inr','(g:γ)','Sum.inr g','Sum.inr (Sum.inr g)']]){
 const E=`sumAssocCF ${C} α β γ`, inv=n.includes('symm_apply');
 cases.push(c(n,`∀ {α:Type u} {β:Type v} {γ:Type w} ${binder},(${E}).${inv?'invFun':'toFun'} (${inv?output:input})=${inv?input:output}`,'α β γ '+binder[1],`exact ${inv?'inverseViaForwardPA':'forwardViaInversePA'} (${E}) (${input}) (${output}) rfl`))
}
for(const [stem,E,field] of [['sumProdDistrib','sumProdCF','leftsum'],['prodSumDistrib','prodSumCF','rightsum']]){
 const eq=`${E} ${C} α β γ`
 const inpL=field==='leftsum'?'(Sum.inl a,g)':'(a,Sum.inl b)';const outL=field==='leftsum'?'Sum.inl (a,g)':'Sum.inl (a,b)';const bindL=field==='leftsum'?'(a:α) (g:γ)':'(a:α) (b:β)';
 const inpR=field==='leftsum'?'(Sum.inr b,g)':'(a,Sum.inr g)';const outR=field==='leftsum'?'Sum.inr (b,g)':'Sum.inr (a,g)';const bindR=field==='leftsum'?'(b:β) (g:γ)':'(a:α) (g:γ)';
 const pintL=field==='leftsum'?'(p:α×γ)':'(p:α×β)',pintR=field==='leftsum'?'(p:β×γ)':'(p:α×γ)';
 const pinL=field==='leftsum'?'(Sum.inl p.1,p.2)':'(p.1,Sum.inl p.2)',pinR=field==='leftsum'?'(Sum.inr p.1,p.2)':'(p.1,Sum.inr p.2)';
 for(const [suf,bd,inp,out] of [['apply_left',bindL,inpL,outL],['apply_right',bindR,inpR,outR]])cases.push(c('Equiv.'+stem+'_'+suf,`∀ {α:Type u} {β:Type v} {γ:Type w} ${bd},(${eq}).toFun ${inp}=${out}`,'α β γ '+(bd.match(/\((.):/g).map(x=>x[1]).join(' ')),`exact forwardViaInversePA (${eq}) ${inp} (${out}) rfl`))
 for(const [suf,bd,inp,out] of [['symm_apply_left',pintL,pinL,'Sum.inl p'],['symm_apply_right',pintR,pinR,'Sum.inr p']])cases.push(c('Equiv.'+stem+'_'+suf,`∀ {α:Type u} {β:Type v} {γ:Type w} ${bd},(${eq}).invFun (${out})=${inp}`,'α β γ p',`exact inverseViaForwardPA (${eq}) ${inp} (${out}) rfl`))
}
const S=`sumComplCF ${C} p`
for(const [n,ty,intro,pf] of [
 ['Equiv.sumCompl_apply_inl',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] (x:{a // p a}),(${S}).toFun (Sum.inl x)=x.1`,'α p inst x',`exact forwardViaInversePA (${S}) (Sum.inl x) x.1 (by change sumComplBackCF p x.1=Sum.inl x;unfold sumComplBackCF;rw [dif_pos x.2])`],
 ['Equiv.sumCompl_apply_inr',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] (x:{a // ¬p a}),(${S}).toFun (Sum.inr x)=x.1`,'α p inst x',`exact forwardViaInversePA (${S}) (Sum.inr x) x.1 (by change sumComplBackCF p x.1=Sum.inr x;unfold sumComplBackCF;rw [dif_neg x.2])`],
 ['Equiv.sumCompl_symm_apply_of_pos',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] {a:α} (h:p a),(${S}).invFun a=Sum.inl ⟨a,h⟩`,'α p inst a h',`exact inverseViaForwardPA (${S}) (Sum.inl ⟨a,h⟩) a rfl`],
 ['Equiv.sumCompl_symm_apply_of_neg',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] {a:α} (h:¬p a),(${S}).invFun a=Sum.inr ⟨a,h⟩`,'α p inst a h',`exact inverseViaForwardPA (${S}) (Sum.inr ⟨a,h⟩) a rfl`],
 ['Equiv.sumCompl_symm_apply_pos',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] (x:{a // p a}),(${S}).invFun x.1=Sum.inl x`,'α p inst x',`exact inverseViaForwardPA (${S}) (Sum.inl x) x.1 rfl`],
 ['Equiv.sumCompl_symm_apply_neg',`∀ {α:Type u} {p:α→Prop} [DecidablePred p] (x:{a // ¬p a}),(${S}).invFun x.1=Sum.inr x`,'α p inst x',`exact inverseViaForwardPA (${S}) (Sum.inr x) x.1 rfl`]
])cases.push(c(n,ty,intro,pf))
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sum-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native nested sum associativity, sum/product distributivity and decidable predicate complement equivalences with PA finite tag exhaustiveness certifying both inverse maps; pointwise source coordinates derived through certified opposite inverse, not bare definitional aliases.'})
