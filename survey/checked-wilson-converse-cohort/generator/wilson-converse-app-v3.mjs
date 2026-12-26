import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {sub as Sub,factorial as F,modEq as M,remainder as R,coprime as C,gcd as G} from '../tools/graphs.mjs'
import {pos,iff,forward,reverse,factor,addCan,dvdLE} from '../tools/divisibility.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,k,f,d,p,a,b,c,i,j,x,y,z,t,q,r,u,w]=vars('n k f divisor prime a b c i j x y z t q r u w')
const D=dvd(n,s(f));
lemma('wilson_modulus_nonzero',[n,f],[D],neg(eq(n,0)),intro(mp(eq(s(f),0),['nz',f],apply('dvd_zero_left',[s(f)],[change(v=>dvd(v,s(f)),n,0,'hyp','hyp')]))));
const primeHyp=[neg(eq(n,1)),Sub(n,1,k),F(k,f),D];
const nz=apply('wilson_modulus_nonzero',[n,f]);
const n1=pos(n,nz);
const large=strict(1,n,n1,intro(mp(eq(n,1),'hyp',sym())));
const nEq=via(add(1,k),sym(subEq(n,1,k,n1)),'ring');
const nSucc=via(add(1,k),sym(subEq(n,1,k,n1)),'ring');
const nd=mp(eq(n,d),'hyp',sym());
const dpos=pos(d,intro(mp(eq(n,0),nz,apply('dvd_zero_left',[n],[change(v=>dvd(v,n),d,0,'hyp','hyp')]))));
const dlt=strict(d,n,dvdLE(d,n,'hyp',nz),intro(mp(eq(d,n),'hyp','hyp')));
const dk=change(v=>lt(d,v),n,s(k),via(add(1,k),sym(subEq(n,1,k,n1)),'ring'),dlt);
const dle=unsucc(d,k,dk);
const divFact=invoke([x],[F(k,x)],dvd(d,x),[f],['hyp'],apply('nat_dvd_factorial',[d,k],[dpos,dle]));
const divSum=apply('dvd_trans',[d,n,s(f)]);
const divOne=apply('dvd_remove_left',[d,f,1],[divFact,change(v=>dvd(d,v),s(f),add(f,1),'ring',divSum)]);
const improper=absurd(mp(eq(d,1),'hyp',apply('dvd_one',[d],[divOne])));
const each=gen(d,intros(2,cases(eq(d,n),eq(d,n),'hyp',absurd(mp(eq(d,1),'hyp',apply('dvd_one',[d],[divOne]))))));
// Primality: n>1 and every divisor is 1 or n. The proper-divisor case contradicts d | factorial and d | factorial+1.
lemma('wilson_converse',[n,k,f],primeHyp,Pr(n),both(large,each));
const names=['beta_append','wilson_modulus_nonzero','wilson_converse'];
lemma('scope_wilson_converse',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));
const proof=request('scope_wilson_converse'); console.log('claims',names.length,'bytes',JSON.stringify(proof).length);if(process.argv.includes('--dump'))console.log(JSON.stringify(proof));
if(process.argv.includes('--trial')||process.argv.includes('--verify')){
 const task=['pa',proof[1],'?'], worker=prover([]); try{if(process.argv.includes('--trial')) console.log(JSON.stringify(await worker.trials(task,[proof[2]])));else {const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok)console.log(JSON.stringify(r));else {saveResult(r,'.work/wilson-converse-app-checked');console.log('checked',Date.now()-now)}}}finally{worker.close()}
}
