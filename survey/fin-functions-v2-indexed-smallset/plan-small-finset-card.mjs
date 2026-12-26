import {vars,add,le,lemma,request} from '../../tools/calculus.mjs';
import {plus} from '../../tools/order.mjs';
import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const [n,b,k]=vars('length bound increment');
lemma('small_finset_card_step',[n,b,k],[le(n,b),le(k,1)],le(add(n,k),add(b,1)),plus(n,b,k,1,'hyp','hyp'));
const r=request('small_finset_card_step'),known=new Set(json('pa.json').map(e=>e[0])),cut=json('pa.json').find(e=>e[0]==='nat_le_succ_iff_eq_or_le')[1],ast=['and',r[1],cut],task=['pa',ast,'?'],proof=['library',(r[2][0]==='library'?r[2][1]:[]).filter(e=>!known.has(e[0])),['both',r[2][0]==='library'?r[2][2]:r[2],['use','nat_le_succ_iff_eq_or_le']]],id='smallset_'+sha(line(task)).slice(0,16),rows=[],P='Peanlib.SmallFinsetCard.';
const base='∀ {α:Type u} [DecidableEq α] ';
const addRow=(name,as,stmt,host,extra=[])=>rows.push({name:'Finset.'+name,task,proof,ast,id,binders:['α','inst',...as,...extra],normalizedType:base+'{'+as.join(' ') +':α},'+stmt,host:host.startsWith('(')?'('+P+host.slice(1):P+host,normalizedOnly:true,polymorphic:true,smallFinsetSupport:true});
for(const [name,kind,as] of [['two','pair',['a','b']],['three','tri',['a','b','c']],['four','quad',['a','b','c','d']],['five','quint',['a','b','c','d','e']],['six','sext',['a','b','c','d','e','f']]]){
 const args=as.join(' '); addRow('card_le_'+name,as,'('+P+kind+' '+args+').length≤'+as.length,kind+'Bound certificate '+args);}
const pair='('+P+'pair a b).length';
addRow('card_pair_eq_one_or_two',['a','b'],pair+'=1∨'+pair+'=2','pairOneTwo certificate a b');
addRow('card_pair_eq_two_iff',['a','b'],pair+'=2↔a≠b','pairTwo certificate a b');
addRow('card_pair',['a','b'],'a≠b→'+pair+'=2','(pairTwo certificate a b).mpr h',['h']);
addRow('card_triple_eq_three_iff',['a','b','c'],'('+P+'tri a b c).length=3↔a≠b∧a≠c∧b≠c','triEq certificate a b c');
for(const r of rows)if(!r.name.startsWith('Finset.card_le_')){const as=r.binders.slice(2).filter(x=>x!=='h');r.binders=['α',...as,'inst',...(r.binders.includes('h')?['h']:[])];r.normalizedType=r.normalizedType.replace('[DecidableEq α] {'+as.join(' ')+':α},','{'+as.join(' ')+':α} [DecidableEq α],')}
save('.work/fin-functions/plans-small-finset-all.json',pretty(rows));save('.work/fin-functions/plans-small-finset-card.json',pretty(rows.filter(r=>r.name.startsWith('Finset.card_le_'))));save('.work/fin-functions/plans-small-finset-unindexed.json',pretty(rows.filter(r=>!r.name.startsWith('Finset.card_le_'))));