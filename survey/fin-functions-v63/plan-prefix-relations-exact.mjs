import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-prefix-exact.json')[0],P='Peanlib.PrefixRelationsExact.',rows=[];
const add=(name,binders,host)=>rows.push({...p,name:'List.'+name,binders,normalizedType:null,rawFirst:true,normalizedOnly:false,host:P+host,polymorphic:true,prefixRelationsSupport:true});
for(const [kind,prefix] of [['IsPrefix','prefix'],['IsSuffix','suffix'],['IsInfix','infix']]){
 add(kind+'.flatten',['α','l','r','h'],prefix+'Flatten certificate l r h');
 add(kind+'.flatMap',['α','β','l','r','h','f'],prefix+'FlatMap certificate l r h f');
 add(kind+'.nodup',['α','l','r','h','hn'],prefix+'Nodup certificate l r h hn');}
add('IsPrefix.reduceOption',['α','l','r','h'],'prefixReduce certificate l r h');
add('infix_antisymm',['α','l','r','h','g'],'infixAnti certificate l r h g');
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-prefix-relations-exact.json',pretty(rows.filter(x=>ns.has(x.name))));