import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-list-length-exact.json')[0],rows=[],P='Peanlib.MultisetSmallCardExact.',C='Peanlib.MultisetCountClean.cardCF', F=P+'fromList', A='∀ {α:Type u} ', S='∀ {α:Type u} {s:Multiset α}, ';
function row(name,binders,host,normalizedType){rows.push({...p,name:'Multiset.'+name,binders,normalizedType,host:P+host,normalizedOnly:false,rawFirst:true,polymorphic:true,multisetCountSupport:true,listBoolSupport:true,natCountSupport:true,natCountExtra:true,multisetSmallCardSupport:true})}
row('coe_card',['α','l'],'cardRead certificate l',A+'(l:List α), '+C+' ('+F+' l)=l.length');
row('card_zero',['α'],'cardZero certificate α','∀ {α:Type u}, '+C+' ('+F+' ([]:List α))=0');
row('card_singleton',['α','a'],'cardSingle certificate a',A+'(a:α), '+C+' ('+F+' [a])=1');
row('card_pair',['α','a','b'],'cardPair certificate a b',A+'(a b:α), '+C+' ('+F+' [a,b])=2');
row('card_eq_zero',['α','s'],'cardEqZero certificate s',S+C+' s=0 ↔ s='+F+' []');
row('card_pos',['α','s'],'cardPos certificate s',S+'0<'+C+' s ↔ s≠'+F+' []');
row('card_eq_one',['α','s'],'cardEqOne certificate s',S+C+' s=1 ↔ ∃ a:α,s='+F+' [a]');
row('card_eq_two',['α','s'],'cardEqTwo certificate s',S+C+' s=2 ↔ ∃ a b:α,s='+F+' [a,b]');
row('card_eq_three',['α','s'],'cardEqThree certificate s',S+C+' s=3 ↔ ∃ a b d:α,s='+F+' [a,b,d]');
row('card_eq_four',['α','s'],'cardEqFour certificate s',S+C+' s=4 ↔ ∃ a b d e:α,s='+F+' [a,b,d,e]');
saveCompactPlan('.work/fin-functions/plans-multiset-small-card-exact.json',rows);