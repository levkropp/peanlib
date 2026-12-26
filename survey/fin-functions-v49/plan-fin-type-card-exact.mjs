import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const a=json('.work/fin-functions/plans.json')[0],p=json('.work/fin-functions/plans-sum.json')[0],P='Peanlib.FinTypeCardExact.',rows=[],lib=new Map();
const script=r=>{if(r.proof[0]!=='library')return r.proof;for(const e of r.proof[1]){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return r.proof[2]};
const aa=script(a),pp=script(p),ast=['and',a.ast,p.ast],task=['pa',ast,'?'],proof=['library',[...lib.values()],['both',aa,pp]],id='fintypeexact_'+sha(line(task)).slice(0,16)
function add(name,binders,host,normalizedType=null){rows.push({...p,name,task,ast,proof,id,binders,normalizedType,host:P+host,unitShapeSupport:true,finTypeCardSupport:true,normalizedOnly:!!normalizedType,rawFirst:!normalizedType,polymorphic:false})}
const len='∀ n:Nat,(List.finRange n).length=n';
add('Fintype.card_fin',['n'],'finRangeLength certificate n',len);
add('Finset.card_fin',['n'],'finRangeLength certificate n',len);
add('Fintype.card_fin_lt_of_le',['m','n','h'],'prefixCard certificate m n h','∀ {m n:Nat},m≤n→('+P+'prefixSubtype m n).length=m');
add('fin_injective',[],'finInjective certificate');
add('Fin.val_eq_val_of_heq',['m','n','i','j','h'],'valHeq certificate h');
add("Fin.cast_eq_cast'",['n','m','h'],'castType certificate h','∀ {n m:Nat} (h:Fin n=Fin m), cast h=Fin.cast ('+P+'finInjective Replay.exportedNegative h)');
save('.work/fin-functions/plans-fin-type-card-exact.json',pretty(rows));
