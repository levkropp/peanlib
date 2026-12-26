import '../../tools/proofs.mjs';
import {vars,eq,lt,le,add,mul,lemma,request,apply,both} from '../../tools/calculus.mjs';
import {quotient as Q,remainder as R} from '../../tools/graphs.mjs';
import {succLe} from '../../tools/order.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,b,q,r]=vars('brN brB brQ brR'),bit=add(mul(2,n),b);
lemma('binary_rec_bit_quot',[n,b,q],[le(b,1),Q(bit,2,q)],eq(q,n),apply('quotient_unique',[bit,2,q,n],['hyp',apply('division_quotient',[bit,2,n,b],[both(succLe(b,1),'rfl')])]));
lemma('binary_rec_bit_rem',[n,b,r],[le(b,1),R(bit,2,r)],eq(r,b),apply('remainder_unique',[bit,2,r,b],['hyp',apply('division_remainder',[bit,2,n,b],[both(succLe(b,1),'rfl')])]));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function req(name){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}proofs.push(r[2][2]);}else proofs.push(r[2]);}
for(const name of ['binary_rec_bit_quot','binary_rec_bit_rem'])req(name);const v=i=>['v',i],f=['=', ['+', ['*',2,v(1)],v(0)],0];for(const i of [1,0]){const ast=['all',['all',['imp',f,['=',v(i),0]]]],p=linearScript(ast);if(!p.proof)throw Error('zero bit decomposition');forms.push(ast);proofs.push(p.proof)}
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='natbinaryrec_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.NatBinaryRecExact.',T='∀ {motive:Nat→Sort u} ',std='∀ (b:Bool) (n:Nat), motive n→motive (Nat.bit b n)',prime='∀ (b:Bool) (n:Nat), (n=0→b=true)→motive n→motive (Nat.bit b n)',fromOne='∀ (b:Bool) (n:Nat), n≠0→motive n→motive (Nat.bit b n)';
function addRow(name,binders,host,normalizedType){rows.push({name:'Nat.'+name,task,ast,proof,id,binders,host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,binaryRecSupport:true})}
addRow('bitCasesOn_bit',['motive','step','b','n'],'casesBit certificate step b n',T+`(step:∀ b n,motive (Nat.bit b n)) (b:Bool) (n:Nat), ${P}bitCasesCF (Nat.bit b n) step=step b n`);
addRow('binaryRec_eq',['motive','zero','step','b','n','h'],'recEq certificate zero step b n h',T+`{zero:motive 0} {step:${std}} (b:Bool) (n:Nat), step false 0 zero=zero∨(n=0→b=true) → ${P}binaryRecCF zero step (Nat.bit b n)=step b n (${P}binaryRecCF zero step n)`);
addRow('binaryRec_one',['motive','zero','step'],'recOne certificate zero step',T+`(zero:motive 0) (step:${std}), ${P}binaryRecCF zero step 1=step true 0 zero`);
addRow("binaryRec'_eq",['motive','zero','step','b','n','h'],'recPrimeEq certificate zero step b n h',T+`{zero:motive 0} {step:${prime}} (b:Bool) (n:Nat) (h:n=0→b=true), ${P}binaryRecPrimeCF zero step (Nat.bit b n)=step b n h (${P}binaryRecPrimeCF zero step n)`);
addRow("binaryRec'_one",['motive','zero','step'],'recPrimeOne certificate zero step',T+`(zero:motive 0) (step:${prime}), ${P}binaryRecPrimeCF zero step 1=step true 0 (fun _=>rfl) zero`);
addRow('binaryRecFromOne_eq',['motive','zero','one','step','b','n','h'],'recFromOneEq certificate zero one step b n h',T+`{zero:motive 0} {one:motive 1} {step:${fromOne}} (b:Bool) (n:Nat) (h:n≠0), ${P}binaryRecOneCF zero one step (Nat.bit b n)=step b n h (${P}binaryRecOneCF zero one step n)`);
addRow('binaryRecFromOne_one',['motive','zero','one','step'],'recFromOneOne certificate zero one step',T+`{zero:motive 0} {one:motive 1} (step:${fromOne}), ${P}binaryRecOneCF zero one step 1=one`);
const compact=saveCompactPlan('.work/fin-functions/plans-nat-binaryrec-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);