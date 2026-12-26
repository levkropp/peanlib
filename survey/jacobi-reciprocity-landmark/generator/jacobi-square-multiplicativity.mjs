import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow,sub} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {readQ,readR,identity,remBound} from '../../tools/mod-order.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {readPower} from '../../tools/recursion.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./reciprocity-terminal.mjs')
const [p,a,b,d,l,x,y,z,h0,h1,h2,h3,h4]=vars('p a b predecessor half x y z h0 h1 h2 h3 h4')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8'))
const Euler=lift(raw),Criterion=lift(raw[2][1]),Beta=lift(raw[1]),Dichotomy=lift(raw[2][2])
const Sq=(p,a)=>{const [b]=vars('root');return exists([b],M(p,mul(b,b),a))}
const chs=(a,p,l,z)=>[Pr(p),neg(M(p,a,0)),Q(p,2,l),Pow(a,l,z)]
const dhs=(a,p,d,l,z)=>[Pr(p),neg(M(p,a,0)),sub(p,1,d),Q(p,2,l),Pow(a,l,z),neg(M(p,z,d))]
const nonzeroMod=a=>intro(mp(dvd(p,a),'hyp',apply('mod_eq_zero_dvd',[p,a])))
const crit=(a,z)=>invoke([h0,h1,h2,h3],chs(h0,h1,h2,h3),iff(Sq(h1,h0),M(h1,h3,1)),[a,p,l,z],['hyp',nonzeroMod(a),'hyp','hyp'],left(Dichotomy,right(Beta)))
const p1=apply('nat_prime_one_lt',[p])
const subD=both(intro(via(s(d),'ring',sym())),intro(absurd(conflict(1,p,p1))))
const dich=(a,z)=>invoke([h0,h1,h2,h3,h4],dhs(h0,h1,h2,h3,h4),M(h1,h4,1),[a,p,d,l,z],['hyp',nonzeroMod(a),subD,'hyp','hyp','hyp'],right(Criterion,right(Beta)))
const falseSign=(a,z)=>['dne',intro(mp(Sq(p,a),'hyp',reverse(Sq(p,a),M(p,z,1),crit(a,z),dich(a,z))))]
const trueSign=(a,z)=>forward(Sq(p,a),M(p,z,1),crit(a,z))
const dPos=pos(d,intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(d),'hyp',rw(d,0,'hyp','ring')))))
const dLt=fromEq(s(d),p,sym())
const dNe1=intro(mp(eq(p,2),'hyp',via(s(d),'hyp',rw(d,1,'hyp','ring'))))
const badSign=intro(mp(eq(d,1),dNe1,apply('nat_mod_eq_eq_of_lt_of_lt',[p,d,1],['hyp',dLt,p1])))
const prod=mul(a,b),val=mul(x,y)
const powProd=invoke([h0,h1,h2],[Pow(a,h0,h1),Pow(b,h0,h2)],Pow(prod,h0,mul(h1,h2)),[l,x,y],['hyp','hyp','hyp'],use('power_mul_bases',a,b))
const baseHs=[Euler,Pr(p),neg(eq(p,2)),neg(dvd(p,a)),neg(dvd(p,b)),Q(p,2,l),eq(p,s(d)),Pow(a,l,x),Pow(b,l,y)]
const P=iff(Sq(p,a),Sq(p,b)),goal=iff(Sq(p,prod),P)
const pair=(A,B)=>{
 const sa=A?1:d,sb=B?1:d
 const m=apply('nat_mod_eq_mul',[p,x,sa,y,sb],[A?trueSign(a,x):falseSign(a,x),B?trueSign(b,y):falseSign(b,y)])
 const modFull=A===B?(A?changeM(p,val,1,val,mul(1,1),m):mtrans(p,val,mul(d,d),1,m,apply('scope_qr_pred_square_mod_one',[p,d],['hyp',dPos]))):changeM(p,val,d,val,mul(sa,sb),m)
 if(A===B){
   const sq=reverse(Sq(p,prod),M(p,val,1),crit(prod,val),modFull)
   const equiv=A?both(intro('hyp'),intro('hyp')):both(intro(absurd(mp(Sq(p,a),'hyp'))),intro(absurd(mp(Sq(p,b),'hyp'))))
   return both(intro(equiv),intro(sq))
 }
 const noProd=intro(mp(M(p,d,1),badSign,mtrans(p,d,val,1,msym(p,val,d,modFull),forward(Sq(p,prod),M(p,val,1),crit(prod,val)))))
 const noEquiv=intro(A?mp(Sq(p,b),'hyp',forward(Sq(p,a),Sq(p,b))):mp(Sq(p,a),'hyp',reverse(Sq(p,a),Sq(p,b))))
 return both(intro(absurd(mp(Sq(p,prod),noProd))),intro(absurd(mp(P,noEquiv))))
}
const byCases=cases(goal,Sq(p,a),cases(goal,Sq(p,b),pair(true,true),pair(true,false)),cases(goal,Sq(p,b),pair(false,true),pair(false,false)))
lemma('scope_jacobi_prime_square_mul_values',[p,a,b,l,d,x,y],baseHs,goal,
 have(neg(dvd(p,prod)),apply('nat_prime_not_dvd_mul',[p,a,b]),have(Pow(prod,l,val),powProd,byCases)))
const core=readQ(p,2,l,obtain(d,eq(p,s(d)),posPred(p,ltLe(0,1,p,posSucc(0),weaken(1,p,p1))),readPower(a,l,x,readPower(b,l,y,apply('scope_jacobi_prime_square_mul_values',[p,a,b,l,d,x,y])))))
lemma('scope_jacobi_prime_square_mul',[p,a,b],[Euler,Pr(p),neg(eq(p,2)),neg(dvd(p,a)),neg(dvd(p,b))],goal,core)
lemma('scope_jacobi_square_multiplicativity',[],[Euler],every([p,a,b],impl(Pr(p),neg(eq(p,2)),neg(dvd(p,a)),neg(dvd(p,b)),goal)),gens([p,a,b],intros(4,apply('scope_jacobi_prime_square_mul',[p,a,b]))))
if(!process.env.JACOBI_SQUARE_MUL_LIB)await finish(process.argv[2]??'scope_jacobi_square_multiplicativity','.work/quadratic-reciprocity')
