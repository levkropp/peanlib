import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const rows=loadPlan('.work/fin-functions/plans-chain-transport-exact.json').map(p=>({...p,chainPropagationSupport:true})),p=rows[0],P='Peanlib.ChainPropagationExact.',T='Peanlib.ChainTransportExact.';
function add(n,b,h,ns=P){rows.push({...p,name:'List.'+n,binders:b,host:ns+h})}
function expr(n,b,h){add(n,b,h,'')}
add('IsChain.induction',['α','R','p','l','h','H','ini','x','hx'],'forward certificate R p l h @H ini x hx');
add('IsChain.cons_induction',['α','R','a','p','l','h','H','ini','x','hx'],'forwardCons certificate R p a l h @H ini x hx');
add('IsChain.concat_induction',['α','R','a','b','p','l','h','e','H','ini','x','hx'],'forwardAppend certificate R p a b l h e @H ini x hx');
expr('IsChain.concat_induction_head',['α','R','a','b','p','l','h','e','H','ini'],P+'forwardAppend certificate R p a b l h e @H ini b ('+T+'memAppendRight l (.head []))');
add('IsChain.backwards_induction',['α','R','p','l','h','H','fin','x','hx'],'backward certificate R p l h @H fin x hx');
add('IsChain.backwards_concat_induction',['α','R','b','p','l','h','H','fin','x','hx'],'backwardAppend certificate R p b l h @H fin x hx');
add('IsChain.backwards_cons_induction',['α','R','a','b','p','l','h','e','H','fin','x','hx'],'backwardCons certificate R p a b l h e @H fin x hx');
add('IsChain.backwards_cons_induction_head',['α','R','a','b','p','l','h','e','H','fin'],'backwardCons certificate R p a b l h e @H fin a (.head _)');
add('isChain_attachWith',['α','l','p','hl','R'],'attachIff certificate p l hl R');
add('isChain_attach',['α','l','R'],'attachIff certificate (fun x=>x∈l) l (fun _ h=>h) R');
add('IsChain.isChain_cons',['α','R','l','a','h','H'],'consHeadRule certificate R a l h H');
add('isChain_replicate_of_rel',['α','R','n','a','h'],'chainRep certificate R a n h');
add('isChain_eq_iff_eq_replicate',['α','l'],'eqChain certificate l');
add('isChain_cons_eq_iff_eq_replicate',['α','a','l'],'eqChainCons certificate a l');
add('exists_isChain_cons_of_relationReflTransGen',['α','R','a','b','h'],'chainClosure certificate R a b h');
add('exists_isChain_ne_nil_of_relationReflTransGen',['α','R','a','b','h'],'closureNonempty certificate R a b h');
add('relationReflTransGen_of_exists_isChain',['α','R','l','h','hn'],'relationClosure certificate R l h hn');
add('relationReflTransGen_of_exists_isChain_cons',['α','R','a','b','l','h','e'],'reverseRelationClosure certificate R a b l h e');
add('IsChain.rel_getLast_dropLast',['α','R','l','h','hn'],'relLastTwo certificate R l h hn');
const boundary='Peanlib.LastBoundaryExact.appendNonempty l [b] (fun e=>nomatch e)';
const prefix='∀ {α:Type u} {R:α→α→Prop} {a b:α} (p:α→Prop) (l:List α), (l++[b]).IsChain R → (l++[b]).head ('+boundary+')=a → (∀ ⦃x y:α⦄,R x y→p x→p y) → p a → ';
for(const e of rows){
 if(e.name==='List.IsChain.concat_induction'){e.normalizedType=prefix+'∀ x∈l++[b],p x'}
 if(e.name==='List.IsChain.concat_induction_head'){e.normalizedType=prefix+'p b'}
 if(e.name==='List.IsChain.rel_getLast_dropLast'){e.normalizedType='∀ {α:Type u} {R:α→α→Prop} {l:List α}, l.IsChain R → ∀ hn:l.dropLast≠[], R (l.dropLast.getLast hn) (l.getLast (fun e=>hn (congrArg List.dropLast e)))'}
}
const cat=(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog(),ns=new Set();
for(const {decls}of cat.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);
console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));
const all=rows.filter(x=>ns.has(x.name));const c=saveCompactPlan('.work/fin-functions/plans-chain-propagation-exact.json',all);
console.log('combined compact plan rows',all.length,'expanded SHA',c.expandedSHA256);