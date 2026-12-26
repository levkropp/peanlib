import {linearScript} from '../../tools/linear-search.mjs';
import {sha,line}from'../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [x,y,z,q,r]=[4,3,2,1,0].map(i=>['v',i]),f=['imp',['=',['+',y,q],x],['imp',['=',['+',z,r],x],['imp',['lt',y,z],['lt',r,q]]]],ast=Array.from({length:5}).reduce(a=>['all',a],f),p=linearScript(ast);if(!p.proof)throw Error('subtraction distance linear proof failed');const task=['pa',ast,'?'],id='natupto_'+sha(line(task)).slice(0,16),rows=[{name:'Nat.Upto.wf',task,ast,proof:p.proof,id,binders:['p','h'],host:'Peanlib.NatUptoExact.wellFounded certificate h',natUptoSupport:true}];const compact=saveCompactPlan('.work/fin-functions/plans-nat-upto-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);
