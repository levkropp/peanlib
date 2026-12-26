import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan} from '../../tools/divisibility.mjs'
import {readQ,identity} from '../../tools/mod-order.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {evenDvd} from '../../tools/even.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./reciprocity-terminal.mjs')
const prevRaw=JSON.parse(fs.readFileSync(new URL('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence/full-target.json',import.meta.url),'utf8'))
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const QR=lift(prevRaw)
const [p,q,l,m,u,t,h0,h1,L,M0]=vars('p q l m quotient t h0 h1 L M')
const Sq=(p,q)=>{const [b]=vars('root');return exists([b],M(p,mul(b,b),q))}
const rem2=both(intro('rfl'),intro(both(witness(1),witness(0,'ring'))))
for(const r of [1,3]){
 const valNot=r===1?ne(1,2,witness(0)):intro(mp(eq(2,3),ne(2,3,witness(0)),sym()))
 const no2=intro(mp(eq(r,2),valNot,apply('remainder_unique',[2,4,r,2],[change(t=>R(t,4,r),p,2,'hyp','hyp'),rem2])))
 lemma('scope_qr_modfour_'+r+'_ne_two',[p],[R(p,4,r)],neg(eq(p,2)),no2)
 const odd=apply('scope_qr_odd_prime_half',[p,l],['hyp',no2,'hyp']) // only used as named lemma below
 const b=r===1?mul(4,u):add(mul(4,u),2)
 const inv=identity(p,4,u,r)
 const bal=addRightCan(add(l,l),b,1,via(s(add(l,l)),'ring',p,sym('hyp'),add(mul(4,u),r),sym(inv),'ring'))
 const target=r===1?add(u,u):add(add(u,u),1)
 const lEq=mulCancel(l,target,2,via(add(l,l),'ring',b,bal,'ring'),intro(mp(eq(0,2),ne(0,2,posSucc(1)),sym())))
 const result=r===1?witness(u,lEq):intro(mp(dvd(2,add(mul(2,u),1)),use('nat_two_not_dvd_two_mul_add_one',u),
  change(t=>dvd(2,t),l,add(mul(2,u),1),via(target,lEq,'ring'),evenDvd(l))))
 lemma('scope_qr_modfour_half_'+r,[p,l],[Pr(p),R(p,4,r),Q(p,2,l)],r===1?Ev(l):neg(Ev(l)),
  have(neg(eq(p,2)),apply('scope_qr_modfour_'+r+'_ne_two',[p]),
  have(eq(p,s(add(l,l))),apply('scope_qr_odd_prime_half',[p,l]),
  readQ(p,4,u,result))))
}

const cond=(p,q)=>[Pr(p),Pr(q),neg(eq(p,2)),neg(eq(q,2)),neg(eq(p,q))]
const qrGoal=(p,q,L,M0)=>conj(Q(p,2,L),Q(q,2,M0),iff(Ev(mul(L,M0)),iff(Sq(p,q),Sq(q,p))))
const qrCall=invoke([h0,h1],cond(h0,h1),exists([L,M0],qrGoal(h0,h1,L,M0)),[p,q])
const evenProd=reverse(Ev(mul(L,M0)),either(Ev(L),Ev(M0)),use('nat_even_mul',L,M0),intro(absurd(mp(Ev(L),'hyp',apply('scope_qr_modfour_half_1',[p,L])))))
const sqIff=iff(Sq(p,q),Sq(q,p))
const c1Goal=iff(Sq(p,q),Sq(q,p))
const same=change(t=>iff(Sq(p,t),Sq(t,p)),p,q,'hyp',both(intro('hyp'),intro('hyp')))
const c1Distinct=have(neg(eq(p,2)),apply('scope_qr_modfour_1_ne_two',[p]),obtainAll([L,M0],qrGoal(p,q,L,M0),qrCall,unpack([Q(p,2,L),Q(q,2,M0),iff(Ev(mul(L,M0)),sqIff)],'hyp',forward(Ev(mul(L,M0)),sqIff,'hyp',evenProd))))
const c1=[Pr(p),Pr(q),R(p,4,1),neg(eq(q,2))]
lemma('scope_qr_one_mod_four',[p,q],[QR,...c1],c1Goal,cases(c1Goal,eq(p,q),same,c1Distinct))

const oddProd=intro(mp(Ev(M0),apply('scope_qr_modfour_half_3',[q,M0]),mp(neg(Ev(L)),forward(Ev(mul(L,M0)),either(Ev(L),Ev(M0)),use('nat_even_mul',L,M0)),apply('scope_qr_modfour_half_3',[p,L]))))
const notIff=intro(mp(Ev(mul(L,M0)),oddProd,reverse(Ev(mul(L,M0)),sqIff)))
const flip=both(intro(intro(mp(sqIff,notIff,both(intro('hyp'),intro('hyp'))))),
 intro(['dne',intro(mp(sqIff,notIff,both(intro(absurd(mp(Sq(p,q),'hyp','hyp'))),intro(absurd(mp(Sq(q,p),'hyp','hyp'))))))]))
const c2Goal=iff(Sq(p,q),neg(Sq(q,p)))
const c2=[Pr(p),Pr(q),R(p,4,3),R(q,4,3),neg(eq(p,q))]
lemma('scope_qr_three_mod_four',[p,q],[QR,...c2],c2Goal,
 have(neg(eq(p,2)),apply('scope_qr_modfour_3_ne_two',[p]),have(neg(eq(q,2)),apply('scope_qr_modfour_3_ne_two',[q]),
 obtainAll([L,M0],qrGoal(p,q,L,M0),qrCall,unpack([Q(p,2,L),Q(q,2,M0),iff(Ev(mul(L,M0)),sqIff)],'hyp',flip)))))
const first=every([p,q],impl(...c1,c1Goal)),second=every([p,q],impl(...c2,c2Goal))
lemma('scope_qr_square_corollaries',[],[QR],and(first,second),both(gens([p,q],intros(c1.length,apply('scope_qr_one_mod_four',[p,q]))),gens([p,q],intros(c2.length,apply('scope_qr_three_mod_four',[p,q])))))
await finish(process.argv[2]??'scope_qr_square_corollaries','.work/quadratic-reciprocity')
