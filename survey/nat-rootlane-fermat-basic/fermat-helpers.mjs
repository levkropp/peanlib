import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,odd as O,sub as S} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {nextPower,zeroPower,onePower,stepPower,monoPow,sumPower,powerValue,setPower,peelPower} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse,addCan} from '../../tools/divisibility.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
const [m,n,x,y,z,a,p,b,q,c,r,u,w,k,d,h,j]=vars('fmM fmN fmX fmY fmZ fmA fmP fmB fmQ fmC fmR fmU fmW fmK fmD fmH fmJ')
const Fs=(n,f,a,p)=>[P(2,n,a),P(2,a,p),eq(f,s(p))]
export const F=(n,f)=>{const [a,p]=vars('fmInner fmOuter');return exists([a,p],conj(...Fs(n,f,a,p)))}
const openF=(n,f,a,p,body,d='hyp')=>obtainAll([a,p],conj(...Fs(n,f,a,p)),d,unpack(Fs(n,f,a,p),'hyp',body))
const openTwo=(m,n,x,y,body)=>openF(m,x,a,p,openF(n,y,b,q,body))

const bp=posSucc(1)
const strictP=(i,j,p,q)=>apply('power_strict_exponent',[2,i,j,p,q],[refl(2),'hyp','hyp','hyp'])
const strictInner=apply('power_strict_exponent',[2,m,n,a,b],[refl(2),'hyp','hyp','hyp'])
const strictOuter=apply('power_strict_exponent',[2,a,b,p,q],[refl(2),strictInner,'hyp','hyp'])
const liftLT=change(t=>lt(t,y),s(p),x,sym('hyp'),change(t=>lt(s(p),t),s(q),y,sym('hyp'),succLe(s(p),q,strictOuter)))
lemma('scope_fermat_strict',[m,n,x,y],[lt(m,n),F(m,x),F(n,y)],lt(x,y),openTwo(m,n,x,y,liftLT))
const monoInner=monoPow(2,m,n,a,b,bp,'hyp','hyp','hyp')
const monoOuter=monoPow(2,a,b,p,q,bp,monoInner,'hyp','hyp')
const liftLE=change(t=>le(t,y),s(p),x,sym('hyp'),change(t=>le(s(p),t),s(q),y,sym('hyp'),succLe(p,q,monoOuter)))
lemma('scope_fermat_mono',[m,n,x,y],[le(m,n),F(m,x),F(n,y)],le(x,y),openTwo(m,n,x,y,liftLE))
const bad1=intro(mp(eq(x,y),ne(x,y,apply('scope_fermat_strict',[m,n,x,y],['hyp','hyp','hyp'])),'hyp'))
const bad2=intro(mp(eq(y,x),ne(y,x,apply('scope_fermat_strict',[n,m,y,x],['hyp','hyp','hyp'])),sym('hyp')))
lemma('scope_fermat_inj',[m,n,x,y],[F(m,x),F(n,y),eq(x,y)],eq(m,n),eqLE(m,n,notLt(n,m,bad2),notLt(m,n,bad1)))
const apos=powPos(2,n,a,bp,'hyp')
const pge2=monoPow(2,1,a,2,p,bp,apos,onePower(2),'hyp')
const ge3=change(t=>le(3,t),s(p),x,sym('hyp'),succLe(2,p,pge2))
lemma('scope_fermat_lower',[n,x],[F(n,x)],le(3,x),openF(n,x,a,p,ge3))
const oddProof=obtain(k,eq(a,s(k)),posPred(a,apos),peelPower(2,k,p,r,witness(r,via(s(p),'hyp',s(mul(r,2)),congr(j,s(j),p,mul(r,2),'hyp'),'ring')),change(t=>P(2,t,p),a,s(k),'hyp','hyp')))
lemma('scope_fermat_odd',[n,x],[F(n,x)],O(x),openF(n,x,a,p,oddProof))
function fixedPower(k){if(k===0)return use('power_start',2);const prev=2**(k-1);return powerValue(2,k,mul(prev,2),2**k,'ring',stepPower(2,k-1,prev,fixedPower(k-1)))}
for(const k of [0,1,2]){
 const u=2**k,w=2**u
 const ea=samePower(2,k,a,u,'hyp',fixedPower(k))
 const ep=samePower(2,u,p,w,change(t=>P(2,t,p),a,u,ea,'hyp'),fixedPower(u))
 lemma('scope_fermat_const_'+k,[x],[F(k,x)],eq(x,w+1),openF(k,x,a,p,via(s(p),'hyp',s(w),congr(j,s(j),p,w,ep),'ring')))
}
const nextA=nextPower(2,n,a,b,'hyp','hyp')
const nextP=samePower(2,b,q,mul(p,p),'hyp',setPower(2,add(a,a),b,mul(p,p),via(mul(a,2),'ring',sym(nextA)),sumPower(2,a,a,p,p,'hyp','hyp')))
const oneLE=change(t=>le(1,t),s(p),x,sym('hyp'),succLe(0,p,zero(p)))
const zEq=addCan(z,p,1,via(x,subEq(x,1,z,oneLE,'hyp'),s(p),'hyp','ring'))
const yEq=via(s(q),'hyp',s(mul(p,p)),congr(j,s(j),q,mul(p,p),nextP),congr(j,s(mul(j,j)),p,z,sym(zEq)))
lemma('scope_fermat_succ',[n,x,y,z],[F(n,x),F(s(n),y),S(x,1,z)],eq(y,s(mul(z,z))),openTwo(n,s(n),x,y,yEq))
const t=v('fmTmp');const U=mul(u,u),twoU=mul(2,U),Y2=mul(y,y)
const yRec=apply('scope_fermat_succ',[n,x,y,u],['hyp','hyp','hyp'])
const sqBound=witness(s(mul(U,U)),via(mul(s(U),s(U)),'ring',congr(t,mul(t,t),s(U),y,sym(yRec))))
lemma('scope_fermat_sq_le',[n,x,y,u],[F(n,x),F(s(n),y),S(x,1,u)],le(twoU,Y2),sqBound)
const subY=both(intro(via(s(U),'ring',sym(yRec))),intro(apply('rp_zero_equal',[U],[cancel(U,0,1,convert(add(U,1),add(0,1),y,1,'hyp',via(s(U),'ring',sym(yRec)),'ring'))])))
const zRec=apply('scope_fermat_succ',[s(n),y,z,U],['hyp','hyp',subY])
const zAdd=via(add(twoU,s(mul(U,U))),congr(t,add(twoU,t),z,s(mul(U,U)),zRec),mul(s(U),s(U)),'ring',congr(t,mul(t,t),s(U),y,sym(yRec)))
const wAdd=subEq(Y2,twoU,w,apply('scope_fermat_sq_le',[n,x,y,u],['hyp','hyp','hyp']),'hyp')
lemma('scope_fermat_recurrence2',[n,x,y,z,u,w],[F(n,x),F(s(n),y),F(s(s(n)),z),S(x,1,u),S(Y2,twoU,w)],eq(z,w),addCan(z,w,twoU,via(Y2,zAdd,sym(wAdd))))
lemma('scope_fermat_ne_one',[n,x],[F(n,x)],neg(eq(x,1)),intro(conflict(2,x,apply('scope_fermat_lower',[n,x],['hyp']),trans(x,1,2,fromEq(x,1,'hyp'),use('le_succ',1)))))
const Fm=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
const ids=['power_total','scope_fermat_const_0','scope_fermat_const_1','scope_fermat_const_2','scope_fermat_strict','scope_fermat_mono','scope_fermat_inj','scope_fermat_lower','scope_fermat_odd','scope_fermat_succ','scope_fermat_sq_le','scope_fermat_recurrence2','scope_fermat_ne_one']
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_fermat_basic',[],[],conj(...ids.map(Fm)),pack(ids.map(k=>use(k))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_fermat')).map(([id,r])=>[id,r.formula,r.script])
