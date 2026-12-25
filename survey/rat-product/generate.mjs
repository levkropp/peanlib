import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,conj,ex,all,lemma,apply,use,request,both,intro,intros,gen,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,timesLt,times,posMul,cancelMulLt,conflict} from '../../tools/order.mjs'
import {coprime as C,gcd as G} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {pos,iff,forward} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero,intoG,sameG} from '../../tools/euclid.mjs'
import {scaleDvd,unscaleDvd,gcdOne} from '../../tools/scaling.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,c,d,g,h,p,q,s1,t,f,x,y,k]=vars('num1 num2 den1 den2 g1 g2 reduced_num1 reduced_num2 reduced_den1 reduced_den2 factor rewrite y temp')
const rows=[]
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const flip=(a,b,p)=>apply('coprime_symm',[a,b],[p])
const subC=apply('nat_coprime_of_dvd_left',[f,c,a],['hyp',flip(a,c)])
const fDvdB=forward(D(f,mul(a,b)),D(f,b),apply('nat_coprime_dvd_mul_left',[a,b,f],[subC]))
L('rat_product_coprime_left',[a,b,c],[C(a,c),C(b,c)],C(mul(a,b),c),gen(f,intros(2,commonOne(b,c,f,fDvdB,'hyp'))))
const prodL=(a,b,c,p,q)=>apply('rat_product_coprime_left',[a,b,c],[p,q])
L('rat_product_coprime_grid',[p,q,s1,t],[C(p,s1),C(q,s1),C(p,t),C(q,t)],C(mul(p,q),mul(s1,t)),
  flip(mul(s1,t),mul(p,q),prodL(s1,t,mul(p,q),flip(mul(p,q),s1,prodL(p,q,s1)),flip(mul(p,q),t,prodL(p,q,t)))))
const pd=change(x=>D(mul(g,f),x),mul(g,p),a,'hyp',scaleDvd(g,f,p))
const td=change(x=>D(mul(g,f),x),mul(g,t),d,'hyp',scaleDvd(g,f,t))
const into=intoG(a,d,g,mul(g,f),pd,td)
const divideOne=unscaleDvd(g,f,1,change(x=>D(mul(g,f),x),g,mul(g,1),'ring',into),intro(mp(eq(0,g),ne(0,g),sym())))
L('rat_product_gcd_quot_coprime',[a,d,g,p,t],[G(a,d,g),lt(0,g),eq(mul(g,p),a),eq(mul(g,t),d)],C(p,t),gen(f,intros(2,apply('dvd_one',[f],[divideOne]))))
const scaledDvd=(f,a,g)=>witness(g,via(mul(g,f),'ring','hyp'))
const CpS=apply('nat_coprime_of_dvd',[p,a,s1,c],[scaledDvd(p,a,g),scaledDvd(s1,c,h)])
const CqT=apply('nat_coprime_of_dvd',[q,b,t,d],[scaledDvd(q,b,h),scaledDvd(t,d,g)])
const CpT=apply('rat_product_gcd_quot_coprime',[a,d,g,p,t])
const CqS=apply('rat_product_gcd_quot_coprime',[b,c,h,q,s1])
const prodC=apply('rat_product_coprime_grid',[p,q,s1,t],[CpS,CqS,CpT,CqT])
const mg=mul(g,h),pn=mul(p,q),dn=mul(s1,t),rawN=mul(a,b),rawD=mul(c,d)
const scaleNum=via(mul(mul(g,p),mul(h,q)),'ring',mul(a,mul(h,q)),congr(x,mul(x,mul(h,q)),mul(g,p),a),congr(x,mul(a,x),mul(h,q),b))
const scaleDen=via(mul(mul(h,s1),mul(g,t)),'ring',mul(c,mul(g,t)),congr(x,mul(x,mul(g,t)),mul(h,s1),c),congr(x,mul(c,x),mul(g,t),d))
const scaledG=apply('gcd_scale',[pn,dn,1,mg],[apply('gcd_one_of_coprime',[pn,dn],[prodC])])
const gcdResult=change(x=>G(rawN,rawD,x),mul(mg,1),mg,'ring',
  change(x=>G(rawN,x,mul(mg,1)),mul(mg,dn),rawD,scaleDen,
    change(x=>G(x,mul(mg,dn),mul(mg,1)),mul(mg,pn),rawN,scaleNum,scaledG)))
const hs=[C(a,c),C(b,d),G(a,d,g),G(b,c,h),lt(0,g),lt(0,h),eq(mul(g,p),a),eq(mul(h,q),b),eq(mul(h,s1),c),eq(mul(g,t),d)]
L('rat_product_cross_reduce',[a,b,c,d,g,h,p,q,s1,t],hs,and(C(pn,dn),G(rawN,rawD,mg)),both(prodC,gcdResult))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}