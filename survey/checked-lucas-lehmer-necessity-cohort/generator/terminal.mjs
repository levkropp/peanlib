import '../../tools/proofs.mjs';import fs from 'node:fs';import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,replace,lower} from '../../tools/calculus.mjs';import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,posPred,times,convert,trans,leLt} from '../../tools/order.mjs';import {power as P,modEq as M,remainder as R,quotient as Q,sub as Sub,odd as Odd} from '../../tools/graphs.mjs';import {prime as Pr,divides as dvd,entry as E,either} from '../../tools/sequence.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {zeroPower,stepPower,nextPower,powerValue,setPower} from '../../tools/power.mjs';import {subEq} from '../../tools/truncated.mjs';import {forward,reverse,iff,dvdLE,pos,addRightCan} from '../../tools/divisibility.mjs';import {remBound} from '../../tools/mod-order.mjs';import {msym,mtrans,changeM} from '../../tools/modular.mjs';import {Trace,Step,Pair,Bound,gBase,hBase} from './pair-common.mjs';import {prover,saveResult} from '../../tools/prover.mjs';
const base='.work/lucas-lehmer-necessity152',old='.work/lucas-lehmer-pa151';const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));const goal=p=>read(p)[1];function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raws={general:goal(base+'/general-pair/task.json'),relations:goal(base+'/power-relations/task.json'),shapes:goal(base+'/mersenne-shapes/task.json'),euler:goal(base+'/euler-two-three/task.json')?.[2]?.[2]?.[2],frob:goal(base+'/frobenius-prime-task-candidate.json')[2],bridge:goal(base+'/trace-bridge/task.json'),oldpower:goal(old+'/power/task.json'),oldlucas:goal(old+'/lucas-link/task.json')};const premises=Object.fromEntries(Object.entries(raws).map(([k,a])=>[k,lift(a)]));
function project(key,i,count){let f=premises[key],p='hyp';for(let j=0;j<i;j++){p=right(f[1],p);f=f[2]}if(i<count-1){p=left(f[2],p);f=f[1]}return [f,p]}
function call(key,i,count,ts,ds=[]){let [f,p]=project(key,i,count),T=[...ts],D=[...ds];while(T.length||D.length){if(f.op==='all'&&T.length){let a=T.shift();p=spec(f.x,f.args[0],a,p);f=replace(f.args[0],new Map([[f.x,a]]))}else if(Array.isArray(f)&&f[0]==='imp'&&D.length){p=mp(f[1],p,D.shift());f=f[2]}else throw Error('wrong call '+key+' '+i+' '+JSON.stringify([T.length,D.length,f.op??f[0]]))}return p}
const [q,k,e,N,d,z,l,n,x,y,a,b,c,g,h,i,j,u,w,X,Y,U,W,A,B,C,D,F,G,H,I,J,K,L,R0,S0,T0,Z0,zz,alpha,beta,real,imag,i0]=vars('prime k e N shift lucas half pred x2 x3 rootReal rootImag zReal zImag zFullImag i j omegaHalfReal omegaHalfImag expReal expImag unusedU unusedW A B C D F G H I J K L R0 S0 T0 Z0 last alpha beta real imag i0');
const tr=(q,g,h,n,x,y)=>replace(Trace(q,n,x,y),new Map([[gBase,g],[hBase,h]]));
const readTr=(q,g,h,n,x,y,body,p='hyp')=>obtainAll([x,y],tr(q,g,h,n,x,y),call('general',4,9,[q,g,h,n],[p]),body);
const fixedStep=(q,a,b,x,y)=>and(M(q,add(mul(2,a),mul(3,b)),x),M(q,add(a,mul(2,b)),y));const frule=(q,A,B,C,D,n)=>{const [i,a,b,x,y]=vars('fixed step index left real imag nextReal nextImag');return every([i,a,b,x,y],impl(lt(i,n),E(A,B,i,a),E(C,D,i,b),E(A,B,s(i),x),E(C,D,s(i),y),and(Bound(q,x,y),fixedStep(q,a,b,x,y))))};const fparts=(q,n,x,y,A,B,C,D)=>[E(A,B,0,1),E(C,D,0,0),frule(q,A,B,C,D,n),E(A,B,n,x),E(C,D,n,y)];const Fixed=(q,n,x,y)=>{const [A,B,C,D]=vars('fixed real code stride imaginary code stride');return exists([A,B,C,D],conj(...fparts(q,n,x,y,A,B,C,D)))};
const LRule=(m,shift,A,B,k)=>{const [i,x,y]=vars('lc index value step');return every([i,x],impl(lt(i,k),E(A,B,i,x),ex(y,and(R(add(mul(x,x),shift),m,y),E(A,B,s(i),y)))))};const Lparts=(m,shift,k,z,v,A,B)=>[R(4,m,v),E(A,B,0,v),LRule(m,shift,A,B,k),E(A,B,k,z)];const LTrace=(m,shift,k,z)=>{const [v,A,B]=vars('lucas initial code stride');return exists([v,A,B],conj(...Lparts(m,shift,k,z,v,A,B)))};
const mr=(q,x)=>use('nat_mod_eq_refl',q,x),ma=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_add',[q,x,y,u,w],[h,k]),mm=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_mul',[q,x,y,u,w],[h,k]),ms=(q,x,y,h)=>msym(q,x,y,h),mc=(q,x,y,z,h,k)=>mtrans(q,x,y,z,h,k),scale=(q,x,y,f,h)=>mm(q,f,f,x,y,mr(q,f),h);
const h2=mul(2,e),qexp=s(s(k));const pFull=stepPower(2,s(k),mul(e,2),stepPower(2,k,e));const fullEq=via(mul(mul(e,2),2),samePower(2,qexp,N,mul(mul(e,2),2),'hyp',pFull),'ring');const qPlus=via(N,'hyp',fullEq);const ePos=apply('power_mono_exponent',[2,0,k,1,e],[posSucc(1),zero(k),use('power_start',2),'hyp']);const eGt0=ePos;
const halfPred=posPred(h2,posMul(2,e,posSucc(1),eGt0));const halfEq=via(s(l),'hyp','ring');const lEq=via(s(l),'ring',sym());
const shape=call('shapes',0,2,[q,k,e,l],['hyp','hyp',qPlus,lEq]);const fsShape=[lt(3,q),Q(q,2,l),Odd(l),R(q,8,7)];
const mod3=call('shapes',1,2,[q,k,N],['hyp','hyp','hyp','hyp']);
const primePos=weaken(3,q,'hyp');const qPos=trans(1,3,q,witness(2,'ring'),primePos); // exact lt(0,q)
const qMinus=subEq(q,1,n,qPos);const qSucc=via(add(1,n),'ring',qMinus);const twoExp=stepPower(2,l,x);const twoFull=setPower(2,s(l),h2,mul(x,2),sym('hyp'),twoExp);
const eu=call('euler',0,1,[q,l,n,x,y],Array(9).fill('hyp'));

const qHalfEq=eq(q,s(mul(2,l)));
const qPlusScaled=via(mul(4,e),qPlus,mul(2,h2),'ring',mul(2,add(l,1)),congr(i,mul(2,i),h2,add(l,1),sym(lEq)),'ring');
const qHalf=addRightCan(q,s(mul(2,l)),1,qPlusScaled);
const rootLaw=call('relations',0,2,[q,l,y,a,b],[qPos,'hyp',change(i=>tr(q,0,1,i,a,b),q,s(mul(2,l)),'hyp','hyp')]);
const rootFields=[M(q,a,0),M(q,b,y)];
const frobActual=call('frob',0,1,[n,c,g,a,b],[change(i=>Pr(i),q,s(n),sym(qSucc),'hyp'),change(i=>tr(i,1,1,i,c,g),q,s(n),sym(qSucc),'hyp'),change(i=>tr(i,0,1,i,a,b),q,s(n),sym(qSucc),'hyp')]);
const frob=change(i=>and(M(i,c,add(1,a)),M(i,g,add(0,b))),s(n),q,qSucc,frobActual);
const cOne=mc(q,c,add(1,a),1,left(M(q,g,add(0,b)),frob),changeM(q,add(1,a),1,add(1,a),add(1,0),ma(q,1,1,a,0,mr(q,1),'hyp'),'rfl','ring'));
const gPred=mc(q,g,add(0,b),n,right(M(q,c,add(1,a)),frob),mc(q,add(0,b),b,n,changeM(q,add(0,b),b,b,b,mr(q,b),'ring','rfl'),mc(q,b,y,n,'hyp','hyp')));
const zStep=right(Bound(q,h,i),call('general',6,9,[q,1,1,q,c,g,h,i],['hyp','hyp']));
const rawA=add(mul(1,c),mul(mul(3,1),g));const fromH=ms(q,rawA,h,left(M(q,add(mul(1,c),mul(1,g)),i),zStep));
const modH=mc(q,h,rawA,add(1,mul(3,n)),fromH,changeM(q,rawA,add(1,mul(3,n)),add(mul(1,c),mul(mul(3,1),g)),add(mul(1,1),mul(mul(3,1),n)),ma(q,mul(1,c),mul(1,1),mul(mul(3,1),g),mul(mul(3,1),n),scale(q,c,1,1,'hyp'),scale(q,g,n,mul(3,1),'hyp')),'rfl','ring'));
const shiftH=ma(q,h,add(1,mul(3,n)),2,2,modH,mr(q,2));
const modZero=witnesses([0,3],'ring');
const toZero=changeM(q,add(add(1,mul(3,n)),2),0,mul(3,q),0,modZero,sym(via(add(mul(3,n),3),'ring',mul(3,s(n)),'ring',congr(i0,mul(3,i0),s(n),q,qSucc))),'rfl');
const hZero=mc(q,add(h,2),add(add(1,mul(3,n)),2),0,shiftH,toZero);
const scalePower=call('relations',1,2,[q,h2,mul(x,2),h,i,u,w],[qPos,twoFull,change(i0=>tr(q,1,1,i0,h,i),s(q),mul(2,h2),via(add(q,1),'ring',mul(4,e),qPlus,'ring'),'hyp'),'hyp']);
const twoMod=changeM(q,mul(x,2),2,mul(2,x),mul(2,1),scale(q,x,1,2,'hyp'),'ring','ring');
const hCong=mc(q,h,mul(mul(x,2),u),mul(2,u),left(M(q,i,mul(mul(x,2),w)),scalePower),changeM(q,mul(mul(x,2),u),mul(2,u),mul(u,mul(x,2)),mul(u,2),scale(q,mul(x,2),2,u,twoMod),'ring','ring'));
const finalH=mc(q,add(mul(2,u),2),add(h,2),0,ma(q,mul(2,u),h,2,2,ms(q,h,mul(2,u),hCong),mr(q,2)),'hyp');
const fixed=call('bridge',0,1,[q,e,X,Y],['hyp']);
const norm=call('oldpower',2,5,[q,e,X,Y],['hyp']);
const pair=call('general',8,9,[q,2,1,e,X,Y,e,X,Y,u,w],['hyp','hyp',change(i0=>tr(q,2,1,i0,u,w),h2,add(e,e),'ring','hyp')]);
const double=call('oldlucas',3,5,[q,X,Y,u,w],[norm,pair]);
const squared=mc(q,mul(mul(2,X),mul(2,X)),add(mul(2,u),2),0,ms(q,add(mul(2,u),2),mul(mul(2,X),mul(2,X)),double),'hyp');
const dvdSquare=apply('mod_eq_zero_dvd',[q,mul(mul(2,X),mul(2,X))],[squared]);
const squareEither=forward(dvd(q,mul(mul(2,X),mul(2,X))),either(dvd(q,mul(2,X)),dvd(q,mul(2,X))),apply('nat_prime_dvd_mul',[q,mul(2,X),mul(2,X)]),dvdSquare);
const dvdReal=cases(dvd(q,mul(2,X)),dvd(q,mul(2,X)),'hyp',mp(neg(dvd(q,mul(2,X))),squareEither));
const realZero=apply('dvd_mod_eq_zero_nat',[q,mul(2,X)],[dvdReal]);
const qGt1=leLt(1,3,q,witness(2,'ring'),'hyp');const qGe2=qGt1;
const lcLink=call('oldlucas',4,5,[q,q,d,k,e,z,X,Y],[qGt1,use('divides_self',q),qGe2,'hyp','hyp','hyp','hyp']);
const zMod=mc(q,z,mul(2,X),0,lcLink,realZero);
const termBound=obtain(j,eq(k,s(j)),posPred(k,'hyp'),obtain(zz,and(LTrace(q,d,j,zz),R(add(mul(zz,zz),d),q,z)),call('oldlucas',1,5,[q,d,j,z],[change(i0=>LTrace(q,d,i0,z),k,s(j),'hyp','hyp')]),remBound(add(mul(zz,zz),d),q,z,qPos,right(LTrace(q,d,j,zz)))));
const finalZ=apply('nat_mod_eq_eq_of_lt_of_lt',[q,z,0],[zMod,termBound,qPos]);
const afterPair=readTr(q,2,1,e,X,Y,have(Fixed(q,e,X,Y),fixed,finalZ),qPos);
const afterScale=readTr(q,2,1,h2,u,w,have(M(q,add(mul(2,u),2),0),finalH,afterPair),qPos);
const afterFrob=readTr(q,1,1,s(q),h,i,have(M(q,add(h,2),0),hZero,afterScale),qPos);
const zRoot=readTr(q,1,1,q,c,g,have(M(q,c,1),cOne,have(M(q,g,n),gPred,afterFrob)),qPos);
const trRoot=readTr(q,0,1,q,a,b,unpack(rootFields,rootLaw,zRoot),qPos);
const eulFields=[M(q,x,1),M(q,y,n)];
const halfPowers=readPower(2,l,x,readPower(3,l,y,unpack(eulFields,eu,trRoot)));
const halfData=obtain(n,Sub(q,1,n),use('sub_total',q,1),have(qHalfEq,qHalf,have(R(q,3,1),mod3,halfPowers)));
const main=obtain(l,eq(h2,s(l)),halfPred,unpack(fsShape,shape,halfData));
const cond=[lt(0,k),P(2,k,e),P(2,qexp,N),eq(add(q,1),N),Sub(q,2,d),Pr(q),LTrace(q,d,k,z)];const ordered=['general','relations','shapes','euler','frob','bridge','oldpower','oldlucas'];
lemma('scope_ll_necessity_terminal',[],ordered.map(i=>premises[i]),every([k,e,N,q,d,z],impl(...cond,eq(z,0))),gens([k,e,N,q,d,z],intros(cond.length,main)));
const proof=request('scope_ll_necessity_terminal'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);let raw=task[1];for(const k of ordered){if(JSON.stringify(raw[1])!==JSON.stringify(raws[k]))throw Error('exact closed PA premise diff '+k);raw=raw[2]};fs.writeFileSync(base+'/terminal-task-candidate.json',JSON.stringify(task));const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,7).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,2));process.exitCode=1}else{saveResult(r,base+'/terminal');console.log('checked',r.evidence.sha256.task)}}}finally{await worker.close()}


