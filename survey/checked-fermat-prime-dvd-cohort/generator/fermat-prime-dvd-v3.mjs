import '../tools/proofs.mjs'
import {request,witness,vars,s,add,mul,eq,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {ne,posMul,change} from '../tools/order.mjs'
import {power as P,remainder as R} from '../tools/graphs.mjs'
import {divides as dvd,prime as Pr,either} from '../tools/sequence.mjs'
import {pos,forward,reverse} from '../tools/divisibility.mjs'
import {onePower,zeroPower,peelPower} from '../tools/power.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [p,n,a,b,c,x,y,z,u,r,ap,an,bp,bn,cp,cn]=vars('prime exponent a b c x y z u parity ap an bp bn cp cn')
const nz=a=>neg(eq(a,0));
const sg=(r,x,a,b)=>conj(eq(add(a,b),x),eq(mul(a,b),0),imp(eq(r,0),eq(b,0)))
const split=(n,x,y)=>either(and(eq(x,n),eq(y,0)),and(eq(x,0),eq(y,n)));
lemma('fd_split',[x,ap,an],[eq(add(ap,an),x),eq(mul(ap,an),0)],split(x,ap,an),
 intro(cases(and(eq(ap,0),eq(an,x)),eq(ap,0),both('hyp',via(add(ap,an),rw(ap,0,'hyp','ring'),'hyp')),have(eq(an,0),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))],absurd(mp(and(eq(ap,x),eq(an,0)),'hyp',both(via(add(ap,an),rw(an,0,'hyp','ring'),'hyp'),'hyp')))))))
const divIf=(a,n,x)=>apply('dvd_trans',[p,a,x],['hyp',apply('power_dvd_of_le',[a,1,n,a,x],[pos(n),onePower(a),'hyp'])])
const powerGoal=(n)=>all(x,impl(P(a,n,x),dvd(p,x),dvd(p,a)))
const base=gen(x,intros(2,have(eq(x,1),zeroPower(a,x),absurd(mp(eq(p,1),apply('nat_prime_ne_one',[p]),apply('dvd_one',[p],[rw(1,x,sym(),'hyp')]))))))
const [U,N]=vars('candidatePower exponentBinder'); const ih=invoke([U],[P(a,n,U),dvd(p,U)],dvd(p,a),[u],['hyp','hyp'])
const step=gen(x,intros(2,peelPower(a,n,x,u,have(dvd(p,mul(u,a)),rw(mul(u,a),x,sym(),'hyp'),
 have(either(dvd(p,u),dvd(p,a)),forward(dvd(p,mul(u,a)),either(dvd(p,u),dvd(p,a)),apply('nat_prime_dvd_mul',[p,u,a])),
 cases(dvd(p,a),dvd(p,u),ih,mp(neg(dvd(p,u)),'hyp','hyp')))))))
lemma('fd_prime_power',[p,a],[Pr(p)],all(n,powerGoal(n)),induct(n,base,step))
const splitParts=(X,P,N,bodyPos,bodyNeg)=>have(split(X,P,N),apply('fd_split',[X,P,N]),cases('bot',and(eq(P,X),eq(N,0)),unpack([eq(P,X),eq(N,0)],'hyp',bodyPos),unpack([eq(P,0),eq(N,X)],mp(neg(and(eq(P,X),eq(N,0))),'hyp','hyp'),bodyNeg)))
const dp=(X,P,N)=>unpack([eq(add(P,N),X),eq(mul(P,N),0),imp(eq(r,0),eq(N,0))],'hyp',
 have(split(X,P,N),apply('fd_split',[X,P,N]),cases(and(dvd(p,P),dvd(p,N)),and(eq(P,X),eq(N,0)),
 unpack([eq(P,X),eq(N,0)],'hyp',both(rw(P,X,'hyp','hyp'),rw(N,0,'hyp',use('divides_zero',p)))),
 unpack([eq(P,0),eq(N,X)],mp(neg(and(eq(P,X),eq(N,0))),'hyp','hyp'),both(rw(P,0,'hyp',use('divides_zero',p)),rw(N,X,'hyp','hyp'))))))
lemma('fd_pair_divisibility',[p,r,x,ap,an],[sg(r,x,ap,an),dvd(p,x)],and(dvd(p,ap),dvd(p,an)),dp(x,ap,an))
const L=add(ap,bp),RR=add(an,bn)
const E=eq(add(L,cp),add(RR,cn));
const sumDiv=(x,y)=>apply('dvd_add',[p,x,y])
// normalize the signed equation once inside each coordinate branch.
const eqPos=via(add(L,cp),sym(rw(cp,z,'hyp','ring')),add(RR,cn),'hyp',rw(cn,0,'hyp','ring'))
const eqNeg=via(add(L,cp),sym(rw(cp,0,'hyp','ring')),add(RR,cn),'hyp',rw(cn,z,'hyp','ring'))
const getDiv=(A,B,e)=>apply('dvd_remove_left',[p,A,z],[A===L?sumDiv(ap,bp):sumDiv(an,bn),rw(add(A,z),B,e,A===L?sumDiv(an,bn):sumDiv(ap,bp))])
const last=unpack([eq(add(cp,cn),z),eq(mul(cp,cn),0),imp(eq(r,0),eq(cn,0))],'hyp',
 have(split(z,cp,cn),apply('fd_split',[z,cp,cn]),cases(dvd(p,z),and(eq(cp,z),eq(cn,0)),
 unpack([eq(cp,z),eq(cn,0)],'hyp',getDiv(L,RR,eqPos)),
 unpack([eq(cp,0),eq(cn,z)],mp(neg(and(eq(cp,z),eq(cn,0))),'hyp','hyp'),getDiv(RR,L,sym(eqNeg))))))
lemma('fd_balanced',[p,r,z,ap,an,bp,bn,cp,cn],[dvd(p,ap),dvd(p,an),dvd(p,bp),dvd(p,bn),sg(r,z,cp,cn),E],dvd(p,z),last)
const g=(n)=>impl(Pr(p),dvd(p,a),dvd(p,b),P(a,n,x),P(b,n,y),P(c,n,z),R(n,2,r),sg(r,x,ap,an),sg(r,y,bp,bn),sg(r,z,cp,cn),E,dvd(p,c))

const zeroPowerAt=(a,x)=>apply('power_at_zero',[a,x],[change(t=>P(a,t,x),n,0,'hyp','hyp')])
const pair0=(X,P,N,body)=>unpack([eq(add(P,N),X),eq(mul(P,N),0),imp(eq(r,0),eq(N,0))],'hyp',have(eq(N,0),mp(eq(r,0),'hyp','hyp'),have(eq(P,1),via(add(P,N),sym(rw(N,0,'hyp','ring')),X,'hyp','hyp'),body)))
const eq30=via(add(add(ap,bp),cp),sym(rw(ap,1,'hyp',rw(bp,1,'hyp',rw(cp,1,'hyp','ring')))),add(add(an,bn),cn),'hyp',rw(an,0,'hyp',rw(bn,0,'hyp',rw(cn,0,'hyp','ring'))))
const zeroCase=have(eq(x,1),zeroPowerAt(a,x),have(eq(y,1),zeroPowerAt(b,y),have(eq(z,1),zeroPowerAt(c,z),have(eq(r,0),apply('remainder_zero',[2,r],[change(t=>R(t,2,r),n,0,'hyp','hyp')]),pair0(x,ap,an,pair0(y,bp,bn,pair0(z,cp,cn,absurd(mp(eq(0,3),ne(0,3,witness(2)),sym(eq30))))))))))
const posCase=have(dvd(p,x),divIf(a,n,x),have(dvd(p,y),divIf(b,n,y),
unpack([dvd(p,ap),dvd(p,an)],apply('fd_pair_divisibility',[p,r,x,ap,an]),
unpack([dvd(p,bp),dvd(p,bn)],apply('fd_pair_divisibility',[p,r,y,bp,bn]),
have(dvd(p,z),apply('fd_balanced',[p,r,z,ap,an,bp,bn,cp,cn]),
invoke([U],[P(c,n,U),dvd(p,U)],dvd(p,c),[z],['hyp','hyp'],spec(N,all(U,impl(P(c,N,U),dvd(p,U),dvd(p,c))),n,apply('fd_prime_power',[p,c]))))))))
lemma('scope_fermat_prime_dvd',[],[],every([p,n,a,b,c,x,y,z,r,ap,an,bp,bn,cp,cn],g(n)),gens([p,n,a,b,c,x,y,z,r,ap,an,bp,bn,cp,cn],intros(11,cases(dvd(p,c),eq(n,0),zeroCase,posCase))))
const proof=request('scope_fermat_prime_dvd'),task=['pa',proof[1],'?'];
if(process.argv.includes('--dump')){console.log(JSON.stringify(proof));process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
