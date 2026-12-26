import '../../tools/proofs.mjs';
import {vars,s,le,lt,eq,neg,lemma,request,use} from '../../tools/calculus.mjs';
import {unsucc,strict,ltLe} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [a,b]=vars('diagA diagB');
lemma('diag_cancel',[a,b],[lt(s(a),s(b))],lt(a,b),unsucc(s(a),b,'hyp'));
lemma('diag_separate',[a,b],[lt(a,b),neg(eq(s(a),b))],lt(s(a),b),strict(s(a),b,'hyp','hyp'));
lemma('diag_advance',[a,b],[lt(a,b)],lt(a,s(b)),ltLe(a,b,s(b),'hyp',use('le_succ',b)));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
for(const name of ['diag_cancel','diag_separate','diag_advance']){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0])))lib.set(e[0],e);proofs.push(r[2][2])}else proofs.push(r[2]);}
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='natdiag_'+sha(line(task)).slice(0,16),rows=[{name:'Nat.diag_induction',task,proof,ast,id,binders:['P','ha','hb','hd','a','b','h'],host:'Peanlib.NatDiagExact.diagonal certificate P ha hb hd a b h',natDiagSupport:true}];
const compact=saveCompactPlan('.work/fin-functions/plans-nat-diag-exact.json',rows);console.log(id,rows.length,compact.expandedSHA256);
