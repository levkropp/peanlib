import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-sublists-relations-exact.json')[0],M='Peanlib.SublistsComplementExact.',rows=[];
const add=(name,host)=>rows.push({...p,name:'List.'+name,binders:['α','l','l₁','l₂','h'],normalizedType:null,rawFirst:true,normalizedOnly:false,host,polymorphic:true,sublistsComplementSupport:true,sublistsReverseSupport:true});
add('revzip_sublists',M+'complementAll certificate l l₁ l₂ h');
add("revzip_sublists'",M+'complementPrime certificate l l₁ l₂ h');
const R='Peanlib.SublistsReverseExact.';
for(const [name,host] of [['sublists_reverse','reverseAll'],["sublists_eq_sublists'",'allEqPrime'],["sublists'_reverse",'reversePrime'],["sublists'_eq_sublists",'primeEqAll']]) rows.push({...rows[0],name:'List.'+name,binders:['α','l'],host:R+host+' certificate l'});
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);console.log('uncatalogued',rows.filter(x=>!ns.has(x.name)).map(x=>x.name));save('.work/fin-functions/plans-sublists-complement-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
