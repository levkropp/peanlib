import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-listshape.json')[0],M='Peanlib.TakeWhileExact.',rows=[];
const add=(name,binders,host)=>rows.push({...p,name:'List.'+name,binders,normalizedType:null,rawFirst:true,normalizedOnly:false,host:M+host,polymorphic:true,takeWhileSupport:true});
add('dropWhile_get_zero_not',['α','p','l','hn'],'dropHead certificate p l hn');
add('dropWhile_eq_nil_iff',['α','p','l'],'dropNil certificate p l');
add('dropWhile_eq_self_iff',['α','p','l'],'dropSelf certificate p l');
add('takeWhile_eq_self_iff',['α','p','l'],'takeSelf certificate p l');
add('takeWhile_idem',['α','p','l'],'takeIdem certificate p l');
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-takewhile-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
