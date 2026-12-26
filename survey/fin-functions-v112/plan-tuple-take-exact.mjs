import '../../tools/proofs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],LE=(x,y)=>['le',x,y];
const ast=['all',['all',['imp',LE(add(v(1),1),add(v(0),1)),LE(v(1),v(0))]]];const pf=linearScript(ast);if(!pf.proof)throw Error('unshift proof missing');const proof=pf.proof,task=['pa',ast,'?'],id='fintaketuple_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.FinTupleTakeExact.';
function addRow(name,binders,host){rows.push({name,task,ast,proof,id,binders,host:P+host,normalizedOnly:false,rawFirst:true,polymorphic:true,tupleTakeExactSupport:true})}
addRow('Fin.ofFn_take_eq_take_ofFn',['n','α','m','h','v'],'takeOfFn certificate m n h v');
addRow('Fin.ofFn_take_get',['α','m','l','h'],'takeGet certificate m l h');
const compact=saveCompactPlan('.work/fin-functions/plans-tuple-take-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);