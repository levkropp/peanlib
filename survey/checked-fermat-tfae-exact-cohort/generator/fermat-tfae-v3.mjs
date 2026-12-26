import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {power as P,remainder as R} from '../tools/graphs.mjs'
import {either} from '../tools/sequence.mjs';
import {pos} from '../tools/divisibility.mjs';
import {powPos} from '../tools/fact.mjs'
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

const [da,db,dc,DX,DY,DZ,K]=vars('denA denB denC denPowA denPowB denPowC scale')
const scalePair=(r,X,p,q,K)=>{const s=mul(add(p,q),K);const left=via(s,'ring',rw(add(p,q),X,'hyp'));const prod=via(mul(mul(p,q),mul(K,K)),'ring',rw(mul(p,q),0,'hyp','ring'));const zeroF=intro(rw(q,0,mp(eq(r,0),'hyp','hyp'),'ring'));return unpack([eq(add(p,q),X),eq(mul(p,q),0),imp(eq(r,0),eq(q,0))],'hyp',pack(left,prod,zeroF))};
lemma('fermat_scale_sign',[r,x,ap1,an1,K],[Sg(r,x,ap1,an1)],Sg(r,mul(x,K),mul(ap1,K),mul(an1,K)),scalePair(r,x,ap1,an1,K));
const triple=(x,y,z)=>mul(x,mul(y,z));
const crossEq=(ap,an,bp,bn,cp,cn,DX,DY,DZ)=>eq(add(add(triple(ap,DY,DZ),triple(bp,DX,DZ)),triple(cn,DX,DY)),add(add(triple(an,DY,DZ),triple(bn,DX,DZ)),triple(cp,DX,DY)))
const qArgs=(n,a,b,c,da,db,dc,x,y,z,DX,DY,DZ,r,ap,an,bp,bn,cp,cn)=>[nz(a),nz(b),nz(c),nz(da),nz(db),nz(dc),P(a,n,x),P(b,n,y),P(c,n,z),P(da,n,DX),P(db,n,DY),P(dc,n,DZ),R(n,2,r),Sg(r,x,ap,an),Sg(r,y,bp,bn),Sg(r,z,cp,cn),crossEq(ap,an,bp,bn,cp,cn,DX,DY,DZ)]
const QF=n=>{const [a,b,c,da,db,dc,x,y,z,DX,DY,DZ,r,p,q,s,t,u,v]=vars('qa qb qc da db dc qx qy qz DX DY DZ qr ap an bp bn cp cn');return every([a,b,c,da,db,dc,x,y,z,DX,DY,DZ,r,p,q,s,t,u,v],impl(...qArgs(n,a,b,c,da,db,dc,x,y,z,DX,DY,DZ,r,p,q,s,t,u,v),'bot'))}
const powerProd=(a,b,n,x,y,h='hyp',e='hyp')=>{const [A,B]=vars('powA powB');return invoke([A,B],[P(a,n,A),P(b,n,B)],P(mul(a,b),n,mul(A,B)),[x,y],[h,e],use('power_mul_bases',a,b,n))}
const powerTriple=(a,b,c,n,x,y,z)=>powerProd(a,mul(b,c),n,x,mul(y,z),'hyp',powerProd(b,c,n,y,z))
const positiveTriple=(a,b,c)=>posMul(a,mul(b,c),pos(a),posMul(b,c,pos(b),pos(c)))
const nzTriple=(a,b,c)=>intro(mp(eq(0,triple(a,b,c)),ne(0,triple(a,b,c),positiveTriple(a,b,c)),sym()))
const qa=triple(a,db,dc),qb=triple(b,da,dc),qc=triple(c,da,db),qx=triple(x,DY,DZ),qy=triple(y,DX,DZ),qz=triple(z,DX,DY);
const p1=triple(ap1,DY,DZ),n1=triple(an1,DY,DZ),p2=triple(bp1,DX,DZ),n2=triple(bn1,DX,DZ),p3=triple(cp1,DX,DY),n3=triple(cn1,DX,DY);
const signedApply=()=>{const [A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3]=vars('z1 z2 z3 x1 x2 x3 rr p1 n1 p2 n2 p3 n3');
 return invoke([A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3],zArgs(n,A,B,C,X,Y,Z,R,P1,N1,P2,N2,P3,N3),'bot',[qa,qb,qc,qx,qy,qz,r,p1,n1,p2,n2,p3,n3],
 [nzTriple(a,db,dc),nzTriple(b,da,dc),nzTriple(c,da,db),powerTriple(a,db,dc,n,x,DY,DZ),powerTriple(b,da,dc,n,y,DX,DZ),powerTriple(c,da,db,n,z,DX,DY),'hyp',
 apply('fermat_scale_sign',[r,x,ap1,an1,mul(DY,DZ)]),apply('fermat_scale_sign',[r,y,bp1,bn1,mul(DX,DZ)]),apply('fermat_scale_sign',[r,z,cp1,cn1,mul(DX,DY)]),'hyp'])}
lemma('fermat_signed_to_rat',[n],[ZF(n)],QF(n),gens([a,b,c,da,db,dc,x,y,z,DX,DY,DZ,r,ap1,an1,bp1,bn1,cp1,cn1],intros(17,signedApply())));
const oneNZ=intro(mp(eq(0,1),ne(0,1,witness(0)),sym()))
const qApply=()=>{const [A,B,C,DA,DB,DC,X,Y,Z,DX,DY,DZ,R,P1,N1,P2,N2,P3,N3]=vars('q1 q2 q3 da db dc x y z dx dy dz r p1 n1 p2 n2 p3 n3');
 return invoke([A,B,C,DA,DB,DC,X,Y,Z,DX,DY,DZ,R,P1,N1,P2,N2,P3,N3],qArgs(n,A,B,C,DA,DB,DC,X,Y,Z,DX,DY,DZ,R,P1,N1,P2,N2,P3,N3),'bot',[a,b,c,1,1,1,x,y,z,1,1,1,r,x,0,y,0,z,0],
 ['hyp','hyp','hyp',oneNZ,oneNZ,oneNZ,'hyp','hyp','hyp',use('power_one_base',n),use('power_one_base',n),use('power_one_base',n),'hyp',posSg(x),posSg(y),posSg(z),via(add(x,y),'ring',z,'hyp','ring')])}
lemma('fermat_rat_to_nat',[n],[QF(n)],F(n),gens([a,b,c,x,y,z],intros(7,readR(n,2,r,qApply()))));
lemma('scope_fermat_rat_equiv',[],[],all(n,['iff',F(n),QF(n)]),gen(n,both(intro(apply('fermat_signed_to_rat',[n],[apply('fermat_nat_to_signed',[n],['hyp'])])),intro(apply('fermat_rat_to_nat',[n])))));
lemma('scope_fermat_tfae',[],[],all(n,and(['iff',F(n),ZF(n)],['iff',F(n),QF(n)])),gen(n,both(both(intro(apply('fermat_nat_to_signed',[n])),intro(apply('fermat_signed_to_nat',[n]))),both(intro(apply('fermat_signed_to_rat',[n],[apply('fermat_nat_to_signed',[n],['hyp'])])),intro(apply('fermat_rat_to_nat',[n]))))));
const proof=request('scope_fermat_tfae'),task=['pa',proof[1],'?'];if(process.argv.includes('--dump')){console.log(JSON.stringify(proof));process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
