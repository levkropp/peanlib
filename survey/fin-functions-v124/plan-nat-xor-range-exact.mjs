import './finxor-bitwise-helpers.mjs';
import {vars,v,add,mul,eq,lemma,request,apply,both,witness,via,congr} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const [n,q,t,z]=vars('rangeN rangeQ rangeT rangeZ');
for(let i=0;i<4;i++) {const d=(i+1)%4,quot=i===3?add(q,1):q,base=add(mul(4,q),i),plus=add(base,1);const div=apply('division_remainder',[add(n,1),4,quot,d],[both(witness(3-d,'ring'),via(plus,'ring',congr(z,add(z,1),base,n,'hyp')))]);
 lemma('nat_xor_range_step_'+i,[n,q,t],[eq(base,n),R(add(n,1),4,t)],eq(t,d),apply('remainder_unique',[add(n,1),4,t,d],['hyp',div]));}
const old=loadPlan('.work/fin-functions/plans-fin-xor-exact.json')[0],forms=[old.ast],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function addProof(p){if(p[0]!=='library')return p;for(const e of p[1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return p[2]}
proofs.push(addProof(old.proof));function req(name){const r=request(name);forms.push(r[1]);proofs.push(addProof(r[2]));}
for(const name of ['scope_bw_xor_one_even',...Array.from({length:4},(_,i)=>'nat_xor_range_step_'+i)])req(name);
const I=['v',0],N=['v',1],A=(x,y)=>['+',x,y],M=(x,y)=>['*',x,y],E=(x,y)=>['=',x,y];for(const [i,g] of [[0,E(N,M(2,M(2,I)))],[1,E(A(N,1),M(2,A(M(2,I),1)))]]){const f=['all',['all',['imp',E(A(M(4,I),i),N),g]]],p=linearScript(f);if(!p.proof)throw Error('range parity arithmetic');forms.push(f);proofs.push(p.proof)}
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='natxorrange_'+sha(line(task)).slice(0,16),P='Peanlib.NatXorRangeExact.',Q='Peanlib.FinXorExact.';
const rows=[{...old,name:'Nat.xor_range',task,ast,proof,id,binders:['n'],host:P+'xorRange certificate n',normalizedType:`∀ n:Nat, List.foldl ${Q}cleanXor 0 (List.range (n+1))=${P}expectedCF n`,normalizedOnly:true,rawFirst:false,polymorphic:false,natXorRangeSupport:true}];
const compact=saveCompactPlan('.work/fin-functions/plans-nat-xor-range-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length,lib.size);