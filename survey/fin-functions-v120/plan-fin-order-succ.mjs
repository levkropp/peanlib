import {json} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),P='Peanlib.FinOrderSuccExact.',rows=[];
function addRow(name,binders,host,normalizedType){rows.push({...p,name,binders,host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:false,tupleIndexSupport:true,finOrderSuccSupport:true})}
addRow('Fin.orderSucc_last',['n'],'succLast certificate n',`∀ n:Nat, ${P}succCF (Fin.last n)=Fin.last n`);
addRow('Fin.orderSucc_castSucc',['n','i'],'succCastSucc certificate i',`∀ {n:Nat} (i:Fin n), ${P}succCF i.castSucc=i.succ`);
const compact=saveCompactPlan('.work/fin-functions/plans-fin-order-succ.json',rows);console.log(p.id,compact.expandedSHA256,rows.length);