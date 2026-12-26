import {json,save,pretty} from '../../tools/environment.mjs';import{loadCatalog as defaultCatalog}from'../catalog.mjs';
const p=json('.work/fin-functions/plans-list-max-exact.json')[0],M='Peanlib.ListMaxOpsExact.',N='Peanlib.ListMaxExact.',rows=[];
const add=(name,binders,host,normalizedType)=>rows.push({...p,name:'List.'+name,binders,normalizedType,rawFirst:false,normalizedOnly:true,host:M+host,polymorphic:true,listLengthSupport:true,prefixExactSupport:true,listMaxOpsSupport:true});
const base='∀ {α:Type u} [o:LinearOrder α] ',b=['α','inst'];
for(const k of ['max','min']){
 const max=k==='max',ext=k+'imum',B=max?'WithBot':'WithTop',op=M+(max?'botMax':'topMin'),le=N+(max?'botLE':'topLE'),d=l=>N+k+'Direct ('+l+')',ord=(a,b)=>N+'baseLE ('+a+') ('+b+')',lift=(a,b)=>le+' ('+a+') ('+b+')',val=N+k+'Val Replay.exportedNegative l h';
 add(ext+'_concat',[...b,'a','l'],k+'Concat certificate l a',base+'(a:α) (l:List α),'+d('l++[a]')+'='+op+' ('+d('l')+') (some a)');
 add(ext+'_cons',[...b,'a','l'],k+'Cons certificate l a',base+'(a:α) (l:List α),'+d('a::l')+'='+op+' (some a) ('+d('l')+')');
 add(ext+'_append',[...b,'l','r'],k+'Append certificate l r',base+'(l r:List α),'+d('l++r')+'='+op+' ('+d('l')+') ('+d('r')+')');
 add(max?'maximum_le_of_forall_le':'le_minimum_of_forall_le',[...b,'l','b','h'],k+'All certificate l b h',base+'{l:List α} {b:'+B+' α},(∀ a∈l,'+(max?lift('some a','b'):lift('b','some a'))+')→'+(max?lift(d('l'),'b'):lift('b',d('l'))));
 add(max?'maximum_mono':'minimum_anti',[...b,'l','r','h'],(max?'maxMono':'minAnti')+' certificate l r h',base+'{l r:List α},(∀ {a},a∈l→a∈r)→'+(max?lift(d('l'),d('r')):lift(d('r'),d('l'))));
 add(max?'coe_le_maximum_iff':'minimum_le_coe_iff',[...b,'l','a'],k+'Witness certificate l a',base+'{l:List α} {a:α},'+(max?lift('some a',d('l')):lift(d('l'),'some a'))+'↔∃ b∈l,'+(max?ord('a','b'):ord('b','a')));
 add(max?'le_maximum_of_length_pos_iff':'minimum_of_length_pos_le_iff',[...b,'l','a','h'],k+'ValIff certificate l a h',base+'{l:List α} {a:α} (h:0<l.length),'+(max?ord('a',val):ord(val,'a'))+'↔'+(max?lift('some a',d('l')):lift(d('l'),'some a')));
 add('Perm.'+ext+'_eq',[...b,'l','r','h'],k+'Perm certificate l r h',base+'{l r:List α},l.Perm r→'+d('l')+'='+d('r'));
}
const catalog=process.env.PEANLIB_CATALOG_MODULE?(await import(process.env.PEANLIB_CATALOG_MODULE)).loadCatalog():defaultCatalog();const ns=new Set();for(const {decls}of catalog.files.values())for(const[n,,k]of decls)if(k==='t')ns.add(n);const missing=rows.filter(x=>!ns.has(x.name));console.log('uncatalogued',missing.map(x=>x.name));save('.work/fin-functions/plans-list-max-ops-uncatalogued.json',pretty(missing));save('.work/fin-functions/plans-list-max-ops-exact.json',pretty(rows.filter(x=>ns.has(x.name))));
