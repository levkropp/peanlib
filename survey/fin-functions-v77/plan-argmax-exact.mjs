import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-inits-tails-exact.json')[0],M='Peanlib.ArgMaxExact.',rows=[];
const add=(name,binders,host,normalizedType=null)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,host:M+host,polymorphic:true,argMaxSupport:true});
add('foldl_argAux_eq_none',['α','R','inst','l','o'],'foldNone certificate R l o');
add('not_of_mem_foldl_argAux',['α','R','inst','l','irr','tr','a','m','o','ha','hm'],'memberNoBetter certificate R irr tr l o a m ha hm');
const b=['α','β','inst','inst2','f','l'];
for(const k of ['max','min']){
  add('arg'+k+'_eq_none',b,k+'None certificate f l');
  add('arg'+k+'_mem',[...b,'m','h'],k+'Mem certificate f l m h');
  add('not_lt_of_mem_arg'+k,[...b,'a','m','ha','hm'],k+'NoBetter certificate f l a m ha hm');
  const pred='∀ {α:Type u} {β:Type v} [o:LinearOrder β] {f:α→β} {l:List α} {a m:α},a∈l→m∈@List.arg'+k+' α β '+M+'directPre (@LinearOrder.toDecidableLT β o) f l→';
  const result='@LE.le β '+M+'directPre.toLE '+(k==='max'?'(f a) (f m)':'(f m) (f a)');
  add('le_of_mem_arg'+k,['α','β','inst','f','l','a','m','ha','hm'],k+'Le certificate f l a m ha hm',pred+result);
}
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-argmax-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
