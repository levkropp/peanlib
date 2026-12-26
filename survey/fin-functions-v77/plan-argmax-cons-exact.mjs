import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-argmax-exact.json')[0],M='Peanlib.ArgMaxConsExact.',P='Peanlib.ArgMaxExact.directPre',rows=[];
const add=(name,binders,host,normalizedType)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:false,normalizedOnly:true,host:M+host,polymorphic:true,argMaxConsSupport:true});
const b='∀ {α:Type u} {β:Type v} [o:LinearOrder β] ';
for(const k of ['max','min']){
 const max=k==='max',arg='@List.arg'+k+' α β '+P+' (@LinearOrder.toDecidableLT β o) f ',le=(a,b)=>'@LE.le β '+P+'.toLE (f '+a+') (f '+b+')',lt=(a,b)=>'@LT.lt β '+P+'.toLT (f '+a+') (f '+b+')';
 const ar=max?'a':'b',br=max?'b':'a';
 const cons=b+'(f:α→β) (a:α) (l:List α),'+arg+'(a::l)=Option.casesOn ('+arg+'l) (some a) (fun b=>@ite (Option α) ('+lt(ar,br)+') ((@LinearOrder.toDecidableLT β o) (f '+ar+') (f '+br+')) (some b) (some a))';
 add('arg'+k+'_cons',['α','β','inst','f','a','l'],k+'Cons certificate f a l',cons);
 add('index_of_arg'+k,['α','β','inst','f','deq','l','m','hm','a','ha','hle'],k+'Earliest certificate f l m a hm ha hle',b+'{f:α→β} [DecidableEq α] {l:List α} {m:α},m∈('+arg+'l)→∀ {a:α},a∈l→'+(max?le('m','a'):le('a','m'))+'→l.idxOf m≤l.idxOf a');
 const char='m∈l ∧ (∀ a∈l,'+(max?le('a','m'):le('m','a'))+') ∧ ∀ a∈l,'+(max?le('m','a'):le('a','m'))+'→l.idxOf m≤l.idxOf a';
 for(const mode of ['mem','eq'])add(mode==='mem'?'mem_arg'+k+'_iff':'arg'+k+'_eq_some_iff',['α','β','inst','f','l','m','deq'],k+'Character certificate f l m',b+'{f:α→β} {l:List α} {m:α} [DecidableEq α],'+(mode==='mem'?'m∈('+arg+'l)':arg+'l=some m')+'↔'+char);
}
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-argmax-cons-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
