import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-takewhile-exact.json')[0],M='Peanlib.FindWhileExact.',rows=[];
const add=(name,binders,host,normalizedType=null)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,host:M+host,polymorphic:true,findWhileSupport:true});
add('find?_eq_head?_dropWhile_not',['α','p','l'],'findHead certificate p l');
add('find?_not_eq_head?_dropWhile',['α','p','l'],'findNotHead certificate p l');
const b='∀ {α:Type u} {p:α→Bool} {l:List α} ';
add('find?_eq_head_dropWhile_not',['α','p','l','h'],'findHeadSome certificate p l h',b+'(h:∃ a∈l,p a),l.find? p=some ((l.dropWhile (fun a=>!p a)).head ('+M+'nonemptyFound Replay.exportedNegative p l h))');
add('find?_not_eq_head_dropWhile',['α','p','l','h'],'findNotHeadSome certificate p l h',b+'(h:∃ a∈l,¬p a),l.find? (fun a=>!p a)=some ((l.dropWhile p).head ('+M+'nonemptyNotFound Replay.exportedNegative p l h))');
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-findwhile-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
