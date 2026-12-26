import {save,pretty,sha,line} from '../../tools/environment.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g};
const fs=[wrap(2,[],le(v(0),add(v(1),v(0)))),wrap(3,[le(v(1),v(0))],le(add(v(2),v(1)),add(v(2),v(0)))),wrap(3,[le(v(2),v(1)),le(v(1),v(0))],le(v(2),v(0)))],ps=fs.map(f=>{const p=linearScript(f);if(!p.proof)throw Error(JSON.stringify(p));return p.proof}),ast=fs.reduceRight((r,l)=>['and',l,r]),proof=ps.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='sizekey_'+sha(line(task)).slice(0,16),rows=[],P='Peanlib.ListSizeKey.';
function addRow(name,binders,host){rows.push({name:'List.'+name,task,ast,proof,id,binders,normalizedType:null,host:P+host,sizeKeySupport:true,rawFirst:true,polymorphic:true})}
addRow('sizeOf_cons_le_sizeOf_cons',['α','d','l','r','a','h'],'consMono certificate a l r h');
addRow('sizeOf_kerase',['α','β','d','size','a','l'],'keyEraseSize certificate a l');
addRow('sizeOf_dedupKeys',['α','β','d','size','l'],'dedupSize certificate l');
save('.work/fin-functions/plans-size-key.json',pretty(rows));
