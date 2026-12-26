import '../../tools/proofs.mjs';
import {vars,add,mul,eq,lemma,request} from '../../tools/calculus.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [a,b,p,t]=vars('digit_weight_a digit_weight_b digit_weight_p digit_weight_t');
lemma('digit_weight_step',[a,b,p,t],[],eq(add(mul(a,mul(p,b)),mul(b,t)),mul(b,add(mul(a,p),t))),'ring');
const u=['all',['all',['imp',['lt',['+',['v',0],1],['+',['v',1],1]],['lt',['v',0],['v',1]]]]],lin=linearScript(u);if(!lin.proof)throw Error('native array mapIdx descent');const r=request('digit_weight_step'),known=new Set(json('pa.json').map(e=>e[0])),lib=r[2][0]==='library'?r[2][1].filter(e=>!known.has(e[0])):[],pf=r[2][0]==='library'?r[2][2]:r[2],ast=['and',u,r[1]],proof=['library',lib,['both',lin.proof,pf]],task=['pa',ast,'?'],id='digitweighted_'+sha(line(task)).slice(0,16),P='Peanlib.NatDigitWeightedExact.',rows=[];
function addRow(name,host,normalizedType){rows.push({name:'Nat.'+name,task,ast,proof,id,binders:['b','l'],host:P+host,normalizedType,normalizedOnly:false,rawFirst:true,polymorphic:false,natDigitWeightedSupport:true})}
addRow('ofDigits_eq_sum_mapIdx_aux','zipWeighted certificate b l',`∀ (b:Nat) (l:List Nat), ${P}sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b (i+1)) (List.range l.length))=b*${P}sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b i) (List.range l.length))`);
addRow('ofDigits_eq_sum_mapIdx','ofDigitsWeighted certificate b l',`∀ (b:Nat) (l:List Nat), ${P}hornerCF b l=${P}sumCF (List.mapIdx (fun i a=>a*Nat.pow b i) l)`);
const compact=saveCompactPlan('.work/fin-functions/plans-nat-digit-weighted-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);