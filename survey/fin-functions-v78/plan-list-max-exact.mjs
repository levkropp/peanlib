import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-argmax-exact.json')[0],M='Peanlib.ListMaxExact.',rows=[];
const add=(name,binders,host,normalizedType=null)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,host:M+host,polymorphic:true,listMaxSupport:true});
const pb=['α','inst','inst2','l'],lb=['α','inst','l'];
const PT='∀ {α:Type u} [p:Preorder α] [DecidableLT α] {l:List α} ',LT='∀ {α:Type u} [o:LinearOrder α] {l:List α} ';
for(const k of ['max','min']){
 const max=k==='max',ext=k+'imum',B=max?'WithBot':'WithTop',end=max?'bot':'top',direct=M+k+'Direct l',le=(a,b)=>M+'baseLE ('+a+') ('+b+')',val=M+k+'Val Replay.exportedNegative l h',rawNot=max?'not_maximum_lt_of_mem':'not_lt_minimum_of_mem',rawLe=max?'le_maximum_of_mem':'minimum_le_of_mem';
 add(ext+'_mem',[...pb,'m','h'],k+'RawMem certificate l m h');
 add(ext+'_eq_'+end,pb,k+'RawNone certificate l');
 add(rawNot,[...pb,'a','m','ha','hm'],k+'RawNotLt certificate l a m ha hm');
 add(rawNot+"'",[...pb,'a','ha'],k+'RawNotLtQ certificate l a ha',PT+'{a:α},a∈l→¬@LT.lt ('+B+' α) (@'+B+'.instLT α p.toLT) '+(max?'l.maximum (some a)':'(some a) l.minimum'));
 add(rawLe,[...lb,'a','m','ha','hm'],k+'LeOfMem certificate l a m ha hm',LT+'{a m:α},a∈l→'+direct+'=some m→'+(max?le('a','m'):le('m','a')));
 add(rawLe+"'",[...lb,'a','ha'],k+'MemQ certificate l a ha',LT+'{a:α},a∈l→'+(max?M+'botLE (some a) ('+direct+')':M+'topLE ('+direct+') (some a)'));
 add(ext+'_eq_coe_iff',[...lb,'m'],k+'Eq certificate l m',LT+'{m:α},'+direct+'=some m↔m∈l∧∀ a∈l,'+(max?le('a','m'):le('m','a')));
 add(ext+'_ne_'+end+'_of_ne_nil',[...lb,'h'],k+'Nonempty certificate l h',LT+',l≠[]→'+direct+'≠none');
 add(ext+'_ne_'+end+'_of_length_pos',[...lb,'h'],k+'Positive certificate l h',LT+',0<l.length→'+direct+'≠none');
 add('coe_'+ext+'_of_length_pos',[...lb,'h'],k+'ValCoe certificate l h',LT+'(h:0<l.length),(some ('+val+'):'+B+' α)='+direct);
 add(ext+'_of_length_pos_mem',[...lb,'h'],k+'ValMem certificate l h',LT+'(h:0<l.length),'+val+'∈l');
 add(max?'le_maximum_of_length_pos_of_mem':'minimum_of_length_pos_le_of_mem',[...lb,'a','ha','h'],k+'ValBound certificate l a ha h',LT+'{a:α},a∈l→∀ (h:0<l.length),'+(max?le('a',val):le(val,'a')));
 add(max?'getElem_le_maximum_of_length_pos':'minimum_of_length_pos_le_getElem',[...lb,'i','hi','h'],'get'+(max?'Max':'Min')+' certificate l i hi h',LT+'{i:Nat} (hi:i<l.length) (h:0<l.length),'+(max?le('l.get ⟨i,hi⟩',val):le(val,'l.get ⟨i,hi⟩')));
}
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);const missing=rows.filter(x=>!ns.has(x.name));console.log('uncatalogued',missing.map(x=>x.name));save('.work/fin-functions/plans-list-max-uncatalogued.json',pretty(missing));save('.work/fin-functions/plans-list-max-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
