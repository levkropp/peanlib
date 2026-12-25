import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,conj,ex,all,lemma,apply,use,request,both,intro,intros,gen,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd,pack} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,timesLt,times,posMul,cancelMulLt,conflict} from '../../tools/order.mjs'
import {coprime as C,gcd as G} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {pos,iff,forward} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero,intoG,sameG,ga,gb} from '../../tools/euclid.mjs'
import {scaleDvd,unscaleDvd,dividesMul,mulDivides,cancelCoprime} from '../../tools/scaling.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [ap,an,bp,bn,rp,rn,A,B,g,ad,bd,k,f,t,p,n,c,d]=vars('apos aneg bpos bneg rpos rneg Aden Bden gcd ad bd gcd2 common rewrite positive negative temp divisor')
const rows=[]
function L(id,xs,hs,goal,proof){console.log('register',id);lemma(id,xs,hs,goal,proof);rows.push(id)}
const norm=(p,n)=>eq(mul(p,n),0)
L('rat_add_normal_nonzero',[p,n],[norm(p,n),neg(eq(p,0))],eq(n,0),
 cases(eq(n,0),eq(n,0),'hyp',absurd(mp(eq(0,mul(p,n)),ne(0,mul(p,n),posMul(p,n,pos(p),pos(n))),sym()))))
const zeroD=(d,p,e='hyp')=>change(x=>D(d,x),0,p,sym(e),dvdZero(d))
const pZero=both(zeroD(d,p),change(x=>D(d,x),add(p,n),n,via(add(0,n),congr(t,add(t,n),p,0),'ring'),'hyp'))
const nZero=both(change(x=>D(d,x),add(p,n),p,via(add(p,0),congr(t,add(p,t),n,0),'ring'),'hyp'),zeroD(d,n))
L('rat_add_mag_dvd_parts',[p,n,d],[norm(p,n),D(d,add(p,n))],and(D(d,p),D(d,n)),
  cases(and(D(d,p),D(d,n)),eq(p,0),pZero,have(eq(n,0),apply('rat_add_normal_nonzero',[p,n]),nZero)))
const lhs=add(add(ap,bp),rn),rhs=add(add(an,bn),rp),bal=eq(lhs,rhs)
const ym=add(bp,bn),zm=add(rp,rn),xm=add(ap,an)
const partB=apply('rat_add_mag_dvd_parts',[bp,bn,d]),partR=apply('rat_add_mag_dvd_parts',[rp,rn,d])
const dbp=left(D(d,bn),partB),dbn=right(D(d,bp),partB),drp=left(D(d,rn),partR),drn=right(D(d,rp),partR)
const sumD=(x,y,p,q)=>apply('dvd_add',[d,x,y],[p,q])
const remD=(x,y,p,q)=>apply('dvd_remove_right',[d,x,y],[q,p])
const yes=have(D(d,ap),zeroD(d,ap),have(D(d,lhs),sumD(add(ap,bp),rn,sumD(ap,bp,'hyp',dbp),drn),
  have(D(d,rhs),change(x=>D(d,x),lhs,rhs,'hyp','hyp'),
    sumD(ap,an,'hyp',remD(an,bn,remD(add(an,bn),rp,'hyp',drp),dbn)))))
const no=have(eq(an,0),apply('rat_add_normal_nonzero',[ap,an]),
  have(D(d,an),zeroD(d,an),have(D(d,rhs),sumD(add(an,bn),rp,sumD(an,bn,'hyp',dbn),drp),
    have(D(d,lhs),change(x=>D(d,x),rhs,lhs,sym(),'hyp'),
      sumD(ap,an,remD(ap,bp,remD(add(ap,bp),rn,'hyp',drn),dbp),'hyp')))))
L('rat_add_signed_sum_dvd_left',[ap,an,bp,bn,rp,rn,d],
 [norm(ap,an),norm(bp,bn),norm(rp,rn),bal,D(d,ym),D(d,zm)],D(d,xm),
 cases(D(d,xm),eq(ap,0),yes,no))
const ax=mul(ap,bd),ay=mul(an,bd),bx=mul(bp,ad),by=mul(bn,ad)
const balScaled=eq(add(add(ax,bx),rn),add(add(ay,by),rp))
const scaleNormal=(a,b,k)=>via(mul(mul(a,b),mul(k,k)),'ring',mul(0,mul(k,k)),congr(t,mul(t,mul(k,k)),mul(a,b),0),'ring')
const magScaled=(p,n,k)=>mul(add(p,n),k)
const scaledToRaw=(p,n,k)=>change(t=>D(d,t),magScaled(p,n,k),add(mul(p,k),mul(n,k)),'ring','hyp')
const rawToScaled=(p,n,k,proof)=>change(t=>D(d,t),add(mul(p,k),mul(n,k)),magScaled(p,n,k),'ring',proof)
const scaledHs=[norm(ap,an),norm(bp,bn),norm(rp,rn),balScaled]
L('rat_add_scaled_dvd_left',[ap,an,bp,bn,rp,rn,ad,bd,d],[...scaledHs,D(d,magScaled(bp,bn,ad)),D(d,zm)],D(d,magScaled(ap,an,bd)),
 rawToScaled(ap,an,bd,apply('rat_add_signed_sum_dvd_left',[ax,ay,bx,by,rp,rn,d],[scaleNormal(ap,an,bd),scaleNormal(bp,bn,ad),'hyp','hyp',scaledToRaw(bp,bn,ad),'hyp'])))
L('rat_add_scaled_dvd_right',[ap,an,bp,bn,rp,rn,ad,bd,d],[...scaledHs,D(d,magScaled(ap,an,bd)),D(d,zm)],D(d,magScaled(bp,bn,ad)),
 rawToScaled(bp,bn,ad,apply('rat_add_signed_sum_dvd_left',[bx,by,ax,ay,rp,rn,d],[scaleNormal(bp,bn,ad),scaleNormal(ap,an,bd),'hyp',via(add(add(ax,bx),rn),'ring',add(add(ay,by),rp),'hyp','ring'),scaledToRaw(ap,an,bd),'hyp'])))
const pd=change(x=>D(mul(g,f),x),mul(g,ad),A,'hyp',scaleDvd(g,f,ad))
const td=change(x=>D(mul(g,f),x),mul(g,bd),B,'hyp',scaleDvd(g,f,bd))
const into=intoG(A,B,g,mul(g,f),pd,td)
const divideOne=unscaleDvd(g,f,1,change(x=>D(mul(g,f),x),g,mul(g,1),'ring',into),intro(mp(eq(0,g),ne(0,g),sym())))
L('rat_add_gcd_quot_coprime',[A,B,g,ad,bd],[G(A,B,g),lt(0,g),eq(mul(g,ad),A),eq(mul(g,bd),B)],C(ad,bd),gen(f,intros(2,apply('dvd_one',[f],[divideOne]))))
const flip=(a,b,p)=>apply('coprime_symm',[a,b],[p])
const subC=apply('nat_coprime_of_dvd_left',[f,c,p],['hyp',flip(p,c)])
const fDvdN=forward(D(f,mul(p,n)),D(f,n),apply('nat_coprime_dvd_mul_left',[p,n,f],[subC]))
L('rat_add_coprime_product_left',[p,n,c],[C(p,c),C(n,c)],C(mul(p,n),c),gen(f,intros(2,commonOne(n,c,f,fDvdN,'hyp'))))
const copAdj=apply('rat_add_gcd_quot_coprime',[A,B,g,ad,bd])
const X=xm,Y=ym,Z=zm,Den=mul(ad,B),U=mul(ad,bd),scaledDen=mul(g,Den),scaledZ=mul(g,Z)
const leftD=apply('rat_add_scaled_dvd_left',[ap,an,bp,bn,rp,rn,ad,bd,f],[...scaledHs.map(()=>'hyp'),dividesMul(f,Y,ad,'hyp'),'hyp'])
const rightD=apply('rat_add_scaled_dvd_right',[ap,an,bp,bn,rp,rn,ad,bd,f],[...scaledHs.map(()=>'hyp'),dividesMul(f,X,bd,'hyp'),'hyp'])
const Cfa=apply('nat_coprime_of_dvd_left',[f,ad,bd],['hyp',copAdj])
const Cfb=apply('nat_coprime_of_dvd_left',[f,bd,ad],['hyp',flip(ad,bd,copAdj)])
const fX=cancelCoprime(f,X,bd,leftD,Cfa)
const fY=cancelCoprime(f,Y,ad,rightD,Cfb)
const fA=change(x=>D(f,x),mul(g,ad),A,'hyp',dividesMul(f,g,ad,'hyp'))
const fB=change(x=>D(f,x),mul(g,bd),B,'hyp',dividesMul(f,g,bd,'hyp'))
const zAd=gen(f,intros(2,commonOne(X,A,f,fX,fA)))
const zBd=gen(f,intros(2,commonOne(Y,B,f,fY,fB)))
const commonHs=[...scaledHs,C(X,A),C(Y,B),G(A,B,g),lt(0,g),eq(mul(g,ad),A),eq(mul(g,bd),B)]
const coords=[ap,an,bp,bn,rp,rn,A,B,g,ad,bd]
L('rat_add_coprime_ad',coords,commonHs,C(Z,ad),zAd)
L('rat_add_coprime_bd',coords,commonHs,C(Z,bd),zBd)
const zU=flip(U,Z,apply('rat_add_coprime_product_left',[ad,bd,Z],[flip(Z,ad,apply('rat_add_coprime_ad',coords)),flip(Z,bd,apply('rat_add_coprime_bd',coords))]))
const denEq=via(mul(ad,mul(g,bd)),'ring',congr(t,mul(ad,t),mul(g,bd),B))
const fDen=change(x=>D(f,x),Den,mul(g,U),sym(denEq),'hyp')
const cFU=apply('nat_coprime_of_dvd_left',[f,Z,U],['hyp',zU])
const fg=cancelCoprime(f,g,U,fDen,cFU)
const kDen=change(x=>D(k,x),mul(g,U),Den,denEq,mulDivides(k,g,U,gb(Z,g,k)))
const gResult=pack(ga(Z,g,k),kDen,gen(f,intros(2,intoG(Z,g,k,f,'hyp',fg))))
const hs=[...scaledHs,C(X,A),C(Y,B),G(A,B,g),lt(0,g),eq(mul(g,ad),A),eq(mul(g,bd),B),G(Z,g,k)]
L('rat_add_den_gcd',[ap,an,bp,bn,rp,rn,A,B,g,ad,bd,k],hs,and(G(Z,Den,k),G(scaledZ,scaledDen,mul(g,k))),both(gResult,apply('gcd_scale',[Z,Den,k,g],[gResult])))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}