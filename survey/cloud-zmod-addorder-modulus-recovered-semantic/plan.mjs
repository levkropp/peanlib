import '../../tools/proofs.mjs'
import {entries,request,vars,v,add,mul,eq,lt,le,neg,imp,and,conj,every,impl,all,ex,gen,intro,pack,both,left,right,via,sym,lemma,apply,use,witness,mp,cases,absurd,have,congr,spec} from '../../tools/calculus.mjs'
import {zero,strict,eqLE,change,ne,conflict,notLe,fromEq} from '../../tools/order.mjs'
import {gcd as G, quotient as Q} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {factor,iff,forward,reverse,pos,dvdLE} from '../../tools/divisibility.mjs'
import {ga,gb,intoG,selfDvd,sameDivisors} from '../../tools/euclid.mjs'
import {intoScaled,factorRight,unscaleDvd} from '../../tools/scaling.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,a,g,d,k,u,w,p]=vars('modulus input gcd quotient exponent leftFactor rightFactor characteristic');const tmp=v('congrValue');
const Ord=(n,a,d)=>all(k,iff(D(n,mul(k,a)),D(d,k)));
const exact=apply('mul_quotient_of_dvd',[g,n,d],[ga(n,a,g)]);
const scaled=intoScaled(n,a,g,k,n,factorRight(k,n),'hyp');
const scaled2=change(t=>D(t,mul(g,k)),n,mul(g,d),sym(exact),change(t=>D(n,t),mul(k,g),mul(g,k),'ring',scaled));
const backProof=via(mul(mul(g,d),mul(u,w)),congr(tmp,mul(tmp,mul(u,w)),n,mul(g,d),sym(exact)),via(mul(mul(d,u),mul(g,w)),'ring',via(mul(k,mul(g,w)),congr(tmp,mul(tmp,mul(g,w)),mul(d,u),k,'hyp'),congr(tmp,mul(k,tmp),mul(g,w),a,'hyp'))));
const inv=factor(d,k,u,factor(g,a,w,witness(mul(u,w),backProof),gb(n,a,g)));
lemma('za_reduced',[n,a,g,d,k],[G(n,a,g),Q(n,g,d),neg(eq(g,0))],iff(D(n,mul(k,a)),D(d,k)),both(intro(unscaleDvd(g,d,k,scaled2)),intro(inv)));
const nzFromN=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>D(t,n),g,0,'hyp',ga(n,a,g))])));
const nzFromA=intro(mp(eq(a,0),'hyp',apply('dvd_zero_left',[a],[change(t=>D(t,a),g,0,'hyp',gb(n,a,g))])));
lemma('za_nonzero_modulus',[n,a,g,d],[neg(eq(n,0)),G(n,a,g),Q(n,g,d)],Ord(n,a,d),gen(k,apply('za_reduced',[n,a,g,d,k],['hyp','hyp',nzFromN])));
lemma('za_nonzero_input',[n,a,g,d],[neg(eq(a,0)),G(n,a,g),Q(n,g,d)],Ord(n,a,d),gen(k,apply('za_reduced',[n,a,g,d,k],['hyp','hyp',nzFromA])));
lemma('za_one',[n],[],Ord(n,1,n),gen(k,both(intro(change(t=>D(n,t),mul(k,1),k,'ring','hyp')),intro(change(t=>D(n,t),k,mul(k,1),'ring','hyp')))));
const Ch=(n,p)=>all(k,iff(D(p,k),D(n,k)));
lemma('za_characteristic',[n,p],[Ch(n,p)],eq(p,n),sameDivisors(p,n,reverse(D(p,n),D(n,n),spec(k,iff(D(p,k),D(n,k)),n),selfDvd(n)),forward(D(p,p),D(n,p),spec(k,iff(D(p,k),D(n,k)),p),selfDvd(p))));
const kk=v('annihilatorIndex');
const ordAt=(t)=>spec(kk,iff(D(n,mul(kk,a)),D(d,kk)),t,'hyp');
const annihilate=(t,p)=>reverse(D(n,mul(t,a)),D(d,t),ordAt(t),p);
const dividesOrder=(t,p)=>forward(D(n,mul(t,a)),D(d,t),ordAt(t),p);
const noPositive=all(k,imp(lt(0,k),neg(D(n,mul(k,a)))));
const least=all(k,impl(lt(0,k),D(n,mul(k,a)),le(d,k)));
const zeroToNone=gen(k,intro(intro(mp(eq(0,k),ne(0,k),sym(apply('dvd_zero_left',[k],[change(t=>D(t,k),d,0,'hyp',dividesOrder(k,'hyp'))]))))));
const noneToZero=['dne',intro(mp(D(n,mul(d,a)),mp(lt(0,d),spec(k,imp(lt(0,k),neg(D(n,mul(k,a)))),d,'hyp'),pos(d)),annihilate(d,selfDvd(d))))];
const posLeast=intro(both(annihilate(d,selfDvd(d)),gen(k,intro(intro(dvdLE(d,k,dividesOrder(k,'hyp'),intro(mp(eq(0,k),ne(0,k),sym()))))))));
lemma('za_least_positive',[n,a,d],[Ord(n,a,d)],and(iff(eq(d,0),noPositive),imp(lt(0,d),and(D(n,mul(d,a)),least))),both(both(intro(zeroToNone),intro(noneToZero)),posLeast));
const names={modulus:'za_nonzero_modulus',input:'za_nonzero_input',one:'za_one',characteristic:'za_characteristic',least:'za_least_positive'};
const name=names[process.argv[2]];if(!name)throw Error('mode modulus|input|one|characteristic|least');
const proof=request(name),task=['pa',proof[1],'?'];console.log(name,JSON.stringify(proof).length)
if(process.argv.includes('--dry'))process.exit(0)
const wkr=prover([]);try{const z=await wkr.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!z.ok){console.log(JSON.stringify(z.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{const p=resolve(process.argv[3]);saveResult(z,p);console.log('RETAIN',installReplayArtifacts(z,p));console.log('PASS',z.evidence.sha256,z.evidence.zeroAxiomDeclarations)}}finally{await wkr.close()}
