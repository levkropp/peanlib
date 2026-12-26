import './finxor-bitwise-helpers.mjs';
import {vars,eq,lt,lemma,request,apply,both,intro,witness} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,k,r]=vars('xor_n xor_k xor_r');
lemma('scope_fin_xor_mod_small',[n,k,r],[R(k,n,r),lt(k,n)],eq(r,k),apply('remainder_unique',[k,n,r,k],['hyp',both(intro('rfl'),intro(both('hyp',witness(0,'ring'))))]));
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function req(name){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}proofs.push(r[2][2]);}else proofs.push(r[2]);}
const v=i=>['v',i],A=(a,b)=>['+',a,b],M=(a,b)=>['*',a,b],LT=(a,b)=>['lt',a,b],LE=(a,b)=>['le',a,b],E=(a,b)=>['=',a,b];const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
for(const name of ['power_total','scope_fin_xor_assoc','scope_fin_xor_comm','scope_fin_xor_self','scope_fin_xor_zero'])req(name);
linear('quotient below half',4,[E(A(M(2,v(1)),v(0)),v(2)),LT(v(2),M(v(3),2))],LT(v(1),v(3)));
linear('compose below double',3,[LT(v(1),v(2)),LE(v(0),1)],LT(A(M(2,v(1)),v(0)),M(v(2),2)));
req('scope_fin_xor_mod_small');
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='finxor_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.FinXorExact.',f=P+'finXorCF';
function addRow(name,binders,host,normalizedType){rows.push({name:'Fin.'+name,task,ast,proof,id,binders,host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:false,finXorSupport:true})}
addRow('xor_assoc',['n','k','h','a','b','c'],'finAssoc certificate h a b c',`∀ {n k:Nat}, k=Nat.pow 2 n → ∀ (a b c:Fin k), ${f} (${f} a b) c=${f} a (${f} b c)`);
addRow('xor_comm',['k','a','b'],'finComm certificate a b',`∀ {k:Nat} (a b:Fin k), ${f} a b=${f} b a`);
addRow('xor_self',['k','inst','a'],'finSelf certificate a',`∀ {k:Nat} [${P}CleanNZ k] (a:Fin k), ${f} a a=${P}zeroCF`);
addRow('xor_zero',['k','inst','a'],'finZero certificate a',`∀ {k:Nat} [${P}CleanNZ k] (a:Fin k), ${f} a ${P}zeroCF=a`);
const compact=saveCompactPlan('.work/fin-functions/plans-fin-xor-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length,lib.size);