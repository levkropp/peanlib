import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const s=json('.work/fin-functions/plans-sum.json')[0],p=json('.work/fin-functions/plans-nodup-count.json')[0],P='Peanlib.ListCountErase.';
const lib=new Map(),script=r=>{if(r.proof[0]!=='library')return r.proof;for(const e of r.proof[1]){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return r.proof[2]};
const ss=script(s),ps=script(p),ast=['and',s.ast,p.ast],task=['pa',ast,'?'],proof=['library',[...lib.values()],['both',ss,ps]],id='counterase_'+sha(line(task)).slice(0,16)
const rows=[];
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'List.'+name,task,ast,proof,id,binders,normalizedType,host:P+host,sumSupport:true,eraseIndexSupport:true,dedupCountSupport:true,countEraseSupport:true,normalizedOnly:!!normalizedType,rawFirst:!normalizedType,polymorphic:true})}
const b='∀ {α:Type u} [d:BEq α] [law:LawfulBEq α] ';
add('countP_erase',['α','d','law','p','l','a'],'eraseCount certificate p l a',b+'(p:α→Bool) (l:List α) (a:α), (l.erase a).countP p=l.countP p-@ite Nat (a∈l ∧ p a=true) ('+P+'eraseDecision p l a) 1 0');
add('count_diff',['α','d','law','a','l1','l2'],'countDiff certificate a l1 l2');
add('countP_diff',['α','d','law','l1','l2','h','p'],'countPDiff certificate p l1 l2 h');
save('.work/fin-functions/plans-count-erase.json',pretty(rows));
