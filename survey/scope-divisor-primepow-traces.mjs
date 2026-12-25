import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,unpack} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,notLe,change,weaken,succLe,trans} from '../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {power as P,coprime as C} from '../tools/graphs.mjs'
import {forward,reverse,iff,pos,dvdLE,factor} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {primeNz} from '../tools/prime.mjs'
import {flipC} from '../tools/coprime.mjs'
import {zeroPower,peelPower,stepPower,powerValue} from '../tools/power.mjs'
import {cancelCoprime} from '../tools/scaling.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'

const [p,k,N,d,y,q,t,j,ix,id]=vars('prime exponent power divisor previous divisorTail quotient witness instancePower instanceDivisor')
const target=(k,d)=>{const j=v('factorExponent');return ex(j,and(le(j,k),P(p,j,d)))}
const S=k=>every([N,d],impl(P(p,k,N),dvd(d,N),target(k,d)))
const atZero=zeroPower(p,N)
const dividesOne=change(z=>dvd(d,z),N,1,atZero,'hyp')
const dOne=apply('dvd_one',[d],[dividesOne])
const base=gens([N,d],intros(2,witness(0,both(refl(0),powerValue(p,0,1,d,sym(dOne),use('power_start',p))))))
const coprimePD=reverse(C(p,d),neg(dvd(p,d)),apply('nat_prime_coprime_iff_not_dvd',[p,d]))
const coprimeDP=flipC(p,d,coprimePD)
const dDivProd=change(z=>dvd(d,z),N,mul(y,p),'hyp','hyp')
const dDivPrev=cancelCoprime(d,y,p,dDivProd,coprimeDP)
const ihKeep=invoke([ix,id],[P(p,k,ix),dvd(id,ix)],target(k,id),[y,d],['hyp',dDivPrev])
const keep=obtain(j,and(le(j,k),P(p,j,d)),ihKeep,unpack([le(j,k),P(p,j,d)],'hyp',witness(j,both(trans(j,k,s(k),'hyp',use('le_succ',k)),'hyp'))))
const eqProd=via(mul(mul(p,q),t),'ring',mul(d,t),rw(mul(p,q),d,'hyp'),N,'hyp',mul(y,p),'hyp','ring')
const qDivPrev=witness(t,mulCancel(mul(q,t),y,p,eqProd,primeNz(p)))
const ihAdd=invoke([ix,id],[P(p,k,ix),dvd(id,ix)],target(k,id),[y,q],['hyp',qDivPrev])
const addCase=obtain(j,and(le(j,k),P(p,j,q)),ihAdd,unpack([le(j,k),P(p,j,q)],'hyp',
  witness(s(j),both(succLe(j,k,'hyp'),powerValue(p,s(j),mul(q,p),d,via(mul(p,q),'ring','hyp'),stepPower(p,j,q))))))
const addFactor=factor(p,d,q,factor(d,N,t,addCase))
const advance=gens([N,d],intros(2,peelPower(p,k,N,y,cases(target(s(k),d),dvd(p,d),addFactor,keep))))
lemma('divisor_prime_power_exponent',[p],[Pr(p)],all(k,S(k)),induct(k,base,advance))

const [n,a]=vars('number divisor')
const nz=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),a,0,'hyp','hyp')])))
lemma('divisor_primepow_bounds',[n,a],[neg(eq(n,0)),dvd(a,n)],conj(lt(0,a),le(a,n)),both(pos(a,nz),dvdLE(a,n)))
lemma('divisor_primepow_active',[n,a],[lt(0,a),le(a,n)],neg(eq(n,0)),intro(conflict(0,a,'hyp',change(t=>le(a,t),n,0,'hyp','hyp'))))
const [b]=vars('upper')
lemma('divisor_primepow_order',[a,b],[le(s(a),b)],lt(a,b),'hyp')
const ids=['beta_append','divisor_primepow_bounds','divisor_primepow_active','divisor_primepow_order','divisor_prime_power_exponent','power_pos','power_dvd_of_le','power_strict_exponent','power_mul_exponents','power_at_zero','power_at_one']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_divisor_primepow',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_divisor_primepow',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}

