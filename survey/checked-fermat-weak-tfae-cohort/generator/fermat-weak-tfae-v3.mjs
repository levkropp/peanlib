import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {power as P,remainder as R} from '../tools/graphs.mjs'
import {either} from '../tools/sequence.mjs';
import {pos} from '../tools/divisibility.mjs';
import {powPos} from '../tools/fact.mjs'
import {samePower} from '../tools/recursion.mjs'
import {readR} from '../tools/mod-order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,a,b,c,x,y,z,r,ap1,an1,bp1,bn1,cp1,cn1]=vars('exponent a b c x y z r ap an bp bn cp cn');
const nz=a=>neg(eq(a,0))
const Sg=(r,x,p,q)=>conj(eq(add(p,q),x),eq(mul(p,q),0),imp(eq(r,0),eq(q,0)))
const natArgs=(n,a,b,c,x,y,z)=>[nz(a),nz(b),nz(c),P(a,n,x),P(b,n,y),P(c,n,z),eq(add(x,y),z)]
const F=n=>{const [a,b,c,x,y,z]=vars('fa fb fc fx fy fz');return every([a,b,c,x,y,z],impl(...natArgs(n,a,b,c,x,y,z),'bot'))}
const signedEq=(p,q,s,t,u,v)=>eq(add(add(p,s),v),add(add(q,t),u));
const zArgs=(n,a,b,c,x,y,z,r,p,q,s,t,u,v)=>[...natArgs(n,a,b,c,x,y,z).slice(0,6),R(n,2,r),Sg(r,x,p,q),Sg(r,y,s,t),Sg(r,z,u,v),signedEq(p,q,s,t,u,v)]
const ZF=n=>{const [a,b,c,x,y,z,r,p,q,s,t,u,v]=vars('za zb zc zx zy zz parity ap an bp bn cp cn');return every([a,b,c,x,y,z,r,p,q,s,t,u,v],impl(...zArgs(n,a,b,c,x,y,z,r,p,q,s,t,u,v),'bot'))}
const flt=(n,a,b,c,x,y,z,h='hyp',e='hyp')=>{const [A,B,C,X,Y,Z]=vars('ma mb mc mx my mz');return invoke([A,B,C,X,Y,Z],natArgs(n,A,B,C,X,Y,Z),'bot',[a,b,c,x,y,z],['hyp','hyp','hyp','hyp','hyp','hyp',e],h)}
const pa=(p,q,X)=>and(eq(p,X),eq(q,0)),na=(p,q,X)=>and(eq(p,0),eq(q,X));
const negEq=via(add(ap1,an1),rw(ap1,0,'hyp','ring'),'hyp');
const posEq=via(add(ap1,an1),rw(an1,0,'hyp','ring'),'hyp');
const qZero=['dne',intro(mp(eq(0,mul(ap1,an1)),ne(0,mul(ap1,an1),posMul(ap1,an1,pos(ap1),pos(an1))),sym()))]
lemma('ff_signed_pair_split',[ap1,an1,x],[eq(add(ap1,an1),x),eq(mul(ap1,an1),0)],either(pa(ap1,an1,x),na(ap1,an1,x)),
 intro(cases(na(ap1,an1,x),eq(ap1,0),both('hyp',negEq),have(eq(an1,0),qZero,absurd(mp(pa(ap1,an1,x),'hyp',both(posEq,'hyp')))))));
const sigSplit=(p,q,X,bodyPos,bodyNeg)=>{
 const pp=pa(p,q,X),nn=na(p,q,X);
 return have(either(pp,nn),apply('ff_signed_pair_split',[p,q,X]),
   cases('bot',pp,unpack([eq(p,X),eq(q,0)],'hyp',bodyPos),unpack([eq(p,0),eq(q,X)],mp(neg(pp),'hyp','hyp'),bodyNeg)));
};
const rewrite=(signs,goal)=>{const vals=signs.flatMap(s=>s[2]?[s[0],0,s[1],s[3]]:[s[0],s[3],s[1],0]);
 let d=goal;for(let i=vals.length-2;i>=0;i-=2)d=rw(vals[i],vals[i+1],'hyp',d);return d}
const rawL=add(add(ap1,bp1),cn1),rawR=add(add(an1,bn1),cp1)
const normEq=(aa,bb,cc,L,R)=>{const flags=[[ap1,an1,aa,x],[bp1,bn1,bb,y],[cp1,cn1,cc,z]];return via(rawL,sym(rewrite(flags,'ring')),rawR,'hyp',rewrite(flags,'ring'))}
const imposs=(aa,bb,cc)=>{const L=add(add(x,y),z),eq0=normEq(aa,bb,cc,L,0);
 const e=aa===true&&bb===true&&cc===false?sym(normEq(aa,bb,cc,0,L)):eq0;
 return conflict(0,x,powPos(a,n,x,pos(a),'hyp'),trans(x,L,0,witness(add(y,z),'ring'),fromEq(L,0,e)));
};
const forward=(aa,bb,cc)=>{
 if(!aa&&!bb&&cc)return imposs(aa,bb,cc);
 if(aa&&bb&&!cc)return imposs(aa,bb,cc);
 if(aa===bb&&bb===cc)return flt(n,a,b,c,x,y,z,'hyp',aa?sym(normEq(aa,bb,cc,z,add(x,y))):normEq(aa,bb,cc,add(x,y),z));
 if(aa===cc) return flt(n,a,c,b,x,z,y,'hyp',aa?normEq(aa,bb,cc,add(x,z),y):sym(normEq(aa,bb,cc,y,add(x,z))));
 return flt(n,b,c,a,y,z,x,'hyp',bb?normEq(aa,bb,cc,add(y,z),x):sym(normEq(aa,bb,cc,x,add(y,z))));
};
// Sign flags true = negative. For each of eight branches normalize the balanced
// coordinate equality, then permute the three positive magnitudes.
const direct=(A,B,C)=>{
 const flags=[[ap1,an1,A,x],[bp1,bn1,B,y],[cp1,cn1,C,z]];
 const L=[!A?x:0,!B?y:0,C?z:0],RR=[A?x:0,B?y:0,!C?z:0];
 const l=add(add(...L.slice(0,2)),L[2]),rr=add(add(...RR.slice(0,2)),RR[2]);
 const norm=(lhs,rhs)=>{const lRw=rw(ap1,A?0:x,'hyp',rw(bp1,B?0:y,'hyp',rw(cn1,C?z:0,'hyp','ring')));const rRw=rw(an1,A?x:0,'hyp',rw(bn1,B?y:0,'hyp',rw(cp1,C?0:z,'hyp','ring')));return via(rawL,sym(lRw),rawR,'hyp',rRw)};
 if(!A&&!B&&C)return conflict(0,x,powPos(a,n,x,pos(a),'hyp'),trans(x,add(add(x,y),z),0,witness(add(y,z),'ring'),fromEq(add(add(x,y),z),0,norm(add(add(x,y),z),0))));
 if(A&&B&&!C)return conflict(0,x,powPos(a,n,x,pos(a),'hyp'),trans(x,add(add(x,y),z),0,witness(add(y,z),'ring'),fromEq(add(add(x,y),z),0,sym(norm(0,add(add(x,y),z))))));
 // Exact left/right partition of the three magnitudes. If the two-term
 // side is right, derive the normalized equation in that orientation.
 const leftVals=L.filter(t=>t!==0),rightVals=RR.filter(t=>t!==0);
 const pair=leftVals.length===2?leftVals:rightVals, single=leftVals.length===1?leftVals[0]:rightVals[0];
 const vmap=new Map([[x,a],[y,b],[z,c]]);
 const e=leftVals.length===2?norm(add(...pair),single):sym(norm(single,add(...pair)));
 return flt(n,vmap.get(pair[0]),vmap.get(pair[1]),vmap.get(single),pair[0],pair[1],single,'hyp',e)
};
const allCases=sigSplit(ap1,an1,x,
 sigSplit(bp1,bn1,y,sigSplit(cp1,cn1,z,direct(false,false,false),direct(false,false,true)),sigSplit(cp1,cn1,z,direct(false,true,false),direct(false,true,true))),
 sigSplit(bp1,bn1,y,sigSplit(cp1,cn1,z,direct(true,false,false),direct(true,false,true)),sigSplit(cp1,cn1,z,direct(true,true,false),direct(true,true,true))));
const unpackSg=(X,p,q,body)=>unpack([eq(add(p,q),X),eq(mul(p,q),0),imp(eq(r,0),eq(q,0))],'hyp',body)
lemma('fermat_nat_to_signed',[n],[F(n)],ZF(n),gens([a,b,c,x,y,z,r,ap1,an1,bp1,bn1,cp1,cn1],intros(11,
 unpackSg(x,ap1,an1,unpackSg(y,bp1,bn1,unpackSg(z,cp1,cn1,allCases))))));
const posSg=X=>pack('ring','ring',intro('ring'))
const zF=(n,r)=>{const [A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3]=vars('ba bb bc bx by bz br bp1 bn1 bp2 bn2 bp3 bn3');
 return invoke([A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3],zArgs(n,A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3),'bot',[a,b,c,x,y,z,r,x,0,y,0,z,0],
 ['hyp','hyp','hyp','hyp','hyp','hyp','hyp',posSg(x),posSg(y),posSg(z),via(add(x,y),'ring',z,'hyp','ring')]) };
lemma('fermat_signed_to_nat',[n],[ZF(n)],F(n),gens([a,b,c,x,y,z],intros(7,readR(n,2,r,zF(n,r)))));
lemma('scope_fermat_int_equiv',[],[],all(n,['iff',F(n),ZF(n)]),gen(n,both(intro(apply('fermat_nat_to_signed',[n])),intro(apply('fermat_signed_to_nat',[n])))));

const sameMag=(a,b,c)=>and(eq(a,b),eq(a,c))
const WN=n=>{const [a,b,c,x,y,z]=vars('wa wb wc wx wy wz');return every([a,b,c,x,y,z],impl(...natArgs(n,a,b,c,x,y,z),sameMag(a,b,c)))}
const WZ=n=>{const [a,b,c,x,y,z,r,p,q,s,t,u,v]=vars('wza wzb wzc wzx wzy wzz wparity wap wan wbp wbn wcp wcn');return every([a,b,c,x,y,z,r,p,q,s,t,u,v],impl(...zArgs(n,a,b,c,x,y,z,r,p,q,s,t,u,v),sameMag(a,b,c)))}
const natWeakAt=()=>{const [A,B,C,X,Y,Z]=vars('wa wb wc wx wy wz');return invoke([A,B,C,X,Y,Z],natArgs(n,A,B,C,X,Y,Z),sameMag(A,B,C),[a,b,c,x,y,z])}
const signedWeakAt=(n,r)=>{const [A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3]=vars('wa wb wc wx wy wz wr wp1 wn1 wp2 wn2 wp3 wn3');
  return invoke([A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3],zArgs(n,A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3),sameMag(A,B,C),[a,b,c,x,y,z,r,x,0,y,0,z,0],
 ['hyp','hyp','hyp','hyp','hyp','hyp','hyp',posSg(x),posSg(y),posSg(z),via(add(x,y),'ring',z,'hyp','ring')])}
const uniquePow=(a,b,n,x,y)=>samePower(a,n,x,y,'hyp',change(t=>P(t,n,y),b,a,sym(),'hyp'))
const contradiction=unpack([eq(a,b),eq(a,c)],'hyp',have(eq(x,y),uniquePow(a,b,n,x,y),have(eq(x,z),uniquePow(a,c,n,x,z),have(eq(add(x,x),x),via(add(x,y),rw(y,x,sym(),'ring'),z,'hyp',sym()),conflict(0,x,powPos(a,n,x,pos(a),'hyp'),cancel(x,0,x,fromEq(add(x,x),add(0,x),via(x,'hyp','ring'))))))))

lemma('fermat_weak_nat_to_nat',[n],[WN(n)],F(n),gens([a,b,c,x,y,z],intros(7,have(sameMag(a,b,c),natWeakAt(),contradiction))))
lemma('fermat_weak_signed_to_nat',[n],[WZ(n)],F(n),gens([a,b,c,x,y,z],intros(7,readR(n,2,r,have(sameMag(a,b,c),signedWeakAt(n,r),contradiction)))))
lemma('fermat_nat_to_weak_nat',[n],[F(n)],WN(n),gens([a,b,c,x,y,z],intros(7,absurd(flt(n,a,b,c,x,y,z)))))
const zwFrom=()=>{const [A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3]=vars('wa wb wc wx wy wz wr wp1 wn1 wp2 wn2 wp3 wn3');
 return invoke([A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3],zArgs(n,A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3),'bot',[a,b,c,x,y,z,r,ap1,an1,bp1,bn1,cp1,cn1],Array(11).fill('hyp'),apply('fermat_nat_to_signed',[n]))}
lemma('fermat_nat_to_weak_signed',[n],[F(n)],WZ(n),gens([a,b,c,x,y,z,r,ap1,an1,bp1,bn1,cp1,cn1],intros(11,absurd(zwFrom()))))
lemma('scope_fermat_weak_tfae',[],[],all(n,and(['iff',F(n),WN(n)],['iff',F(n),WZ(n)])),gen(n,both(both(intro(apply('fermat_nat_to_weak_nat',[n])),intro(apply('fermat_weak_nat_to_nat',[n]))),both(intro(apply('fermat_nat_to_weak_signed',[n])),intro(apply('fermat_weak_signed_to_nat',[n]))))));
const proof=request('scope_fermat_weak_tfae'),task=['pa',proof[1],'?'];if(process.argv.includes('--dump')){console.log(JSON.stringify(proof));process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
