import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {prime as Pr,divides as dvd,either} from '../tools/sequence.mjs'
import {division as D,modEq as M} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {iff,forward,reverse,pos,factor} from '../tools/divisibility.mjs'
import {bound} from '../tools/prime.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [a,b,r,t,k,l,n,p,q,x,y]=vars('a b residue second q l n prime divisor x y')
const MP=x=>neg(M(4,x,3)),sq=x=>mul(x,x),Root=n=>{const a=v('root');return ex(a,M(n,add(sq(a),1),0))}
const SF=n=>{const a=v('squareDivisor');return all(a,imp(dvd(sq(a),n),eq(a,1)))},Good=n=>{const a=v('primeDivisor');return all(a,impl(Pr(a),dvd(a,n),MP(a)))},GoodDiv=n=>{const a=v('divisor');return all(a,imp(dvd(a,n),MP(a)))}
const constNe3=e=>intro(mp(eq(e,3),ne(e,3,witness(2-e)),apply('nat_mod_eq_eq_of_lt_of_lt',[4,e,3],['hyp',witness(3-e),witness(0)])))
for(let e=0;e<3;e++)lemma('s2s_not_three_'+e,[],[],MP(e),constNe3(e))
// Avoid disjunction encodings: a helper gives the contradiction if all 0,1,2 are excluded.
lemma('s2s_rem_not_three_impossible',[r],[lt(r,4),MP(r),neg(eq(r,0)),neg(eq(r,1)),neg(eq(r,2))],'bot',
mp(M(4,r,3),'hyp',change(v=>M(4,v,3),3,r,sym(eqLE(r,3,unsucc(r,3),strict(2,r,strict(1,r,pos(r),intro(mp(eq(r,1),'hyp',sym()))),intro(mp(eq(r,2),'hyp',sym()))))),use('nat_mod_eq_refl',4,3))))
const notProd=MP(mul(a,b)),badProd=M(4,mul(a,b),3),Mra=M(4,a,r),Mtb=M(4,b,t)
const modR=(a,r,k)=>change(v=>M(4,v,r),add(mul(4,k),r),a,right(lt(r,4)),use('nat_mod_eq_modulus_mul_add',4,k,r))
const notRem=(a,r)=>intro(mp(M(4,a,3),'hyp',mtrans(4,a,r,3,'hyp','hyp')))
const actual=(i,j)=>{
 const z=i*j,c=z%4,rel=apply('nat_mod_eq_mul',[4,a,i,b,j],[change(v=>M(4,a,v),r,i,'hyp','hyp'),change(v=>M(4,b,v),t,j,'hyp','hyp')])
 const fromBad=mtrans(4,mul(i,j),mul(a,b),3,msym(4,mul(a,b),mul(i,j),rel),'hyp')
 const p=mtrans(4,c,mul(i,j),3,msym(4,mul(i,j),c,witnesses([0,Math.floor(z/4)],'ring')),fromBad)
 return mp(M(4,c,3),use('s2s_not_three_'+c),p)
}
const branchT=i=>cases('bot',eq(t,0),actual(i,0),cases('bot',eq(t,1),actual(i,1),cases('bot',eq(t,2),actual(i,2),apply('s2s_rem_not_three_impossible',[t]))))
lemma('s2s_not_three_mul',[a,b],[MP(a),MP(b)],notProd,
intro(obtainAll([k,r],D(a,4,k,r),apply('division_total',[a,4],[witness(3)]),
unpack([lt(r,4),eq(add(mul(4,k),r),a)],'hyp',
obtainAll([l,t],D(b,4,l,t),apply('division_total',[b,4],[witness(3)]),
unpack([lt(t,4),eq(add(mul(4,l),t),b)],'hyp',
have(Mra,modR(a,r,k),have(Mtb,modR(b,t,l),have(MP(r),notRem(a,r),have(MP(t),notRem(b,t),
cases('bot',eq(r,0),branchT(0),cases('bot',eq(r,1),branchT(1),cases('bot',eq(r,2),branchT(2),apply('s2s_rem_not_three_impossible',[r]))))))))))))))
const factorEq=eq(mul(p,k),n),kDvd=witness(p,via(mul(p,k),'ring','hyp'))
lemma('s2s_good_factor_again',[n,p,k],[Good(n),factorEq],Good(k),
gen(q,intros(2,invoke([x],[Pr(x),dvd(x,n)],MP(x),[q],['hyp',dividesThrough(q,k,n,'hyp',kDvd)]))))
const decrease=(n,p,k)=>change(v=>lt(v,n),mul(1,k),k,'ring',change(v=>lt(mul(1,k),v),mul(p,k),n,'hyp',timesLt(1,p,k,k,bound(p),pos(k,intro(mp(eq(n,0),'hyp',via(mul(p,k),sym(),rw(k,0,'hyp'))))),refl(k))))
const prop=n=>imp(Good(n),MP(n))
const step=(n,ih)=>intro(cases(MP(n),eq(n,0),change(v=>MP(v),0,n,sym(),use('s2s_not_three_0')),cases(MP(n),eq(n,1),change(v=>MP(v),1,n,sym(),use('s2s_not_three_1')),
withPrime(n,p,factor(p,n,k,
have(MP(p),invoke([q],[Pr(q),dvd(q,n)],MP(q),[p]),
have(MP(k),mp(Good(k),ih(k,decrease(n,p,k)),apply('s2s_good_factor_again',[n,p,k])),
change(v=>MP(v),mul(p,k),n,'hyp',apply('s2s_not_three_mul',[p,k])))))))))
lemma('s2s_good_no_three',[],[],all(n,prop(n)),strongInduction(prop,step))
lemma('s2s_good_div',[n],[Good(n)],GoodDiv(n),gen(q,intro(mp(Good(q),spec(x,prop(x),q,use('s2s_good_no_three')),
gen(p,intros(2,invoke([x],[Pr(x),dvd(x,n)],MP(x),[p],['hyp',dividesThrough(p,q,n)])))))))
lemma('s2s_good_div_prime',[n],[GoodDiv(n)],Good(n),gen(p,intros(2,invoke([q],[dvd(q,n)],MP(q),[p]))))
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const raw=JSON.parse(readFileSync('.work/sum-two-squares-squarefree-checked/task.json'))[1],sf=liftRaw(raw[2][2]),[,fwd,bwd]=sf
const forwardP=(p,n)=>{const a=fwd.x,b=fwd.args[0].x;return ap(instantiate([a,b],fwd.args[0].args[0],[p,n],left(bwd)),[Pr(p),'hyp'],[dvd(p,n),'hyp'],[Root(n),'hyp'])}
const backN=n=>ap(instantiate([bwd.x],bwd.args[0],[n],right(fwd)),[SF(n),'hyp'],[Good(n),'hyp'])
lemma('scope_s2s_div_criterion_linked',[n],[sf,SF(n)],iff(Root(n),GoodDiv(n)),
both(intro(apply('s2s_good_div',[n],[gen(p,intros(2,forwardP(p,n)))])),
intro(have(Good(n),apply('s2s_good_div_prime',[n]),backN(n)))))
// Make the prior closed antecedent outermost rather than placing it under n.
lemma('scope_s2s_divisor_linked',[],[sf],all(n,imp(SF(n),iff(Root(n),GoodDiv(n)))),gen(n,intro(apply('scope_s2s_div_criterion_linked',[n]))))
const proof=request('scope_s2s_divisor_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
