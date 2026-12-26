import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-list-max-ops-exact.json')[0],M='Peanlib.ListMaxFoldExact.',N='Peanlib.ListMaxExact.',P='Peanlib.ArgMaxExact.directPre',rows=[];
const add=(name,binders,host,normalizedType=null)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,host:M+host,polymorphic:true,listMaxFoldSupport:true});
const pb=['α','β','inst','inst2','f'],p1=['α','inst','inst2'],b=['α','inst'],base='∀ {α:Type u} [o:LinearOrder α] ';
for(const k of ['max','min']){
 const max=k==='max',K=max?'Max':'Min',ext=k+'imum',B=max?'WithBot':'WithTop',O=max?'OrderBot':'OrderTop',z=max?'⊥':'⊤',arg='arg'+k,direct=N+k+'Direct',le=(a,b)=>N+'baseLE ('+a+') ('+b+')',fold=(l,a)=>'('+l+'.foldr '+M+k+'CF '+a+')',bound='[bd:@'+O+' α '+P+'.toLE] ';
 add(arg+'_nil',pb,'arg'+K+'Nil certificate f');
 add(arg+'_singleton',[...pb,'a'],'arg'+K+'One certificate f a');
 add(arg+'_concat',[...pb,'a','l'],'arg'+K+'Concat certificate f a l');
 add(ext+'_nil',p1,k+'Nil certificate');
 add(ext+'_singleton',[...p1,'a'],k+'One certificate a');
 add('foldr_'+k+'_of_ne_nil',[...b,'ord','l','h'],'fold'+K+' certificate l h',base+bound+'{l:List α},l≠[]→(some '+fold('l',z)+':'+B+' α)='+direct+' l');
 add(max?'max_le_of_forall_le':'le_min_of_forall_le',[...b,'ord','l','a','h'],k+'FoldAll certificate l a h',base+bound+'(l:List α) (a:α),(∀ x∈l,'+(max?le('x','a'):le('a','x'))+')→'+(max?le(fold('l',z),'a'):le('a',fold('l',z))));
 add(max?'le_max_of_le':'min_le_of_le',[...b,'ord','l','a','x','hx','h'],k+'FoldBound certificate l a x '+z+' hx h',base+bound+'{l:List α} {a x:α},x∈l→'+(max?le('a','x'):le('x','a'))+'→'+(max?le('a',fold('l',z)):le(fold('l',z),'a')));
 add(max?"le_max_of_le'":"min_le_of_le'",[...b,'l','a','x','d','hx','h'],k+'FoldBound certificate l a x d hx h',base+'{l:List α} {a x:α} (d:α),x∈l→'+(max?le('a','x'):le('x','a'))+'→'+(max?le('a',fold('l','d')):le(fold('l','d'),'a')));
 add(max?'getD_max?_eq_unbotD_maximum':'getD_min?_eq_untopD_minimum',[...b,'l','d'],k+'Default certificate l d',base+'(l:List α) (d:α),(@List.'+k+'? α o.to'+K+' l).getD d='+B+'.'+(max?'unbotD':'untopD')+' d ('+direct+' l)');
}
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);const missing=rows.filter(x=>!ns.has(x.name));console.log('uncatalogued',missing.map(x=>x.name));save('.work/fin-functions/plans-list-max-fold-uncatalogued.json',pretty(missing));save('.work/fin-functions/plans-list-max-fold-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
