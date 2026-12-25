import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,gap,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,log as L,sub as S} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {nextPower,zeroPower,monoPow} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse} from '../../tools/divisibility.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
const [b,n,m,l,h,k,p,q,g,z,r,u]=vars('dlB dlN dlM dlL dlH dlK dlP dlQ dlG dlZ dlR dlU')
const ZB=(n,l)=>and(imp(eq(n,0),eq(l,0)),imp(neg(eq(n,0)),eq(l,1)))
const upper=(b,n,l)=>{const p=v('lenPower');return all(p,imp(P(b,l,p),lt(n,p)))}
const lower=(b,n,l)=>{const [k,p]=vars('lenK lenP');return every([k,p],impl(eq(s(k),l),P(b,k,p),le(p,n)))}
const general=(b,n,l)=>conj(imp(eq(n,0),eq(l,0)),upper(b,n,l),imp(neg(eq(n,0)),and(lt(0,l),lower(b,n,l))))
export const DL=(b,n,l)=>conj(imp(eq(b,0),ZB(n,l)),imp(eq(b,1),eq(l,n)),imp(le(2,b),general(b,n,l)))
const atBase0=(b,n,l,d='hyp')=>mp(eq(b,0),left(and(imp(eq(b,1),eq(l,n)),imp(le(2,b),general(b,n,l))),d))
const atBase1=(b,n,l,d='hyp')=>mp(eq(b,1),left(imp(le(2,b),general(b,n,l)),right(imp(eq(b,0),ZB(n,l)),d)))
const atBase=(b,n,l,d='hyp',h='hyp')=>mp(le(2,b),right(imp(eq(b,1),eq(l,n)),right(imp(eq(b,0),ZB(n,l)),d)),h)
const baseZero=(b,n,l,d='hyp',h='hyp')=>mp(eq(n,0),left(and(upper(b,n,l),imp(neg(eq(n,0)),and(lt(0,l),lower(b,n,l)))),atBase(b,n,l,d)),h)
const baseUpper=(b,n,l,p,d='hyp',h='hyp')=>{const q=v('lenUp');return invoke([q],[P(b,l,q)],lt(n,q),[p],[h],left(imp(neg(eq(n,0)),and(lt(0,l),lower(b,n,l))),right(imp(eq(n,0),eq(l,0)),atBase(b,n,l,d))))}
const baseLowerPair=(b,n,l,d='hyp',nz='hyp')=>mp(neg(eq(n,0)),right(upper(b,n,l),right(imp(eq(n,0),eq(l,0)),atBase(b,n,l,d))),nz)
const basePos=(b,n,l,d='hyp',nz='hyp')=>left(lower(b,n,l),baseLowerPair(b,n,l,d,nz))
const baseLower=(b,n,l,k,p,d='hyp',nz='hyp',eqP='hyp',powP='hyp')=>{const [a,q]=vars('lenLowI lenLowP');return invoke([a,q],[eq(s(a),l),P(b,a,q)],le(q,n),[k,p],[eqP,powP],right(lt(0,l),baseLowerPair(b,n,l,d,nz)))}
const nonzero=(n)=>intro(mp(eq(0,n),ne(0,n,pos(n)),sym()))
// le_log_at_pow gives k≤g; log_lt_at_pow gives s(g)≤l (g<l).
const lenLogFixed=readPower(b,l,p,have(lt(g,l),apply('log_lt_at_pow',[b,n,g,l,p],[pos(n),'hyp','hyp',baseUpper(b,n,l,p)]),obtain(k,eq(l,s(k)),posPred(l,basePos(b,n,l)),readPower(b,k,q,eqLE(l,s(g),change(t=>le(t,s(g)),s(k),l,sym(),succLe(k,g,apply('le_log_at_pow',[b,n,g,k,q],['hyp','hyp','hyp',baseLower(b,n,l,k,q,'hyp','hyp',sym())]))),'hyp')))))
lemma('scope_dl_log',[b,n,l,g],[le(2,b),neg(eq(n,0)),DL(b,n,l),L(b,n,g)],eq(l,s(g)),lenLogFixed)
const forwardLe=ltLe(n,q,p,baseUpper(b,n,l,q),monoPow(b,l,k,q,p,ltLe(0,1,b,posSucc(0),weaken(1,b,'hyp')),'hyp','hyp','hyp'))
const backwardLe=cases(le(l,k),eq(n,0),change(t=>le(t,k),0,l,sym(baseZero(b,n,l)),zero(k)),notLt(k,l,intro(obtain(h,eq(l,s(h)),posPred(l,basePos(b,n,l)),readPower(b,h,q,conflict(n,p,'hyp',trans(p,q,n,monoPow(b,k,h,p,q,ltLe(0,1,b,posSucc(0),weaken(1,b,'hyp')),unsucc(k,h,change(t=>lt(k,t),l,s(h),'hyp','hyp')),'hyp','hyp'),baseLower(b,n,l,h,q,'hyp','hyp',sym()))))))))
lemma('scope_dl_len_le',[b,n,l,k,p],[le(2,b),DL(b,n,l),P(b,k,p)],['iff',le(l,k),lt(n,p)],both(intro(readPower(b,l,q,forwardLe)),intro(backwardLe)))
const lenIff=apply('scope_dl_len_le',[b,n,l,k,p])
lemma('scope_dl_len_lt',[b,n,l,k,p],[le(2,b),DL(b,n,l),P(b,k,p)],['iff',lt(k,l),le(p,n)],both(intro(notLt(n,p,intro(conflict(k,l,'hyp',reverse(le(l,k),lt(n,p),lenIff))))),intro(notLe(l,k,intro(conflict(n,p,forward(le(l,k),lt(n,p),lenIff),'hyp'))))))
const len0MonoFixed=cases(le(l,h),eq(n,0),change(t=>le(t,h),0,l,sym(mp(eq(n,0),left(imp(neg(eq(n,0)),eq(l,1)),atBase0(b,n,l)))),zero(h)),have(neg(eq(m,0)),intro(mp(eq(n,0),'hyp',apply('rp_zero_equal',[n],[change(t=>le(n,t),m,0,'hyp','hyp')]))),fromEq(l,h,via(1,mp(neg(eq(n,0)),right(imp(eq(n,0),eq(l,0)),atBase0(b,n,l))),sym(mp(neg(eq(m,0)),right(imp(eq(m,0),eq(h,0)),atBase0(b,m,h))))))))
const len1Mono=convert(l,h,n,m,'hyp',atBase1(b,n,l),sym(atBase1(b,m,h)))
const lenGeneralMono=readPower(b,h,p,reverse(le(l,h),lt(n,p),apply('scope_dl_len_le',[b,n,l,h,p]),leLt(n,m,p,'hyp',baseUpper(b,m,h,p))))
lemma('scope_dl_mono',[b,n,m,l,h],[le(n,m),DL(b,n,l),DL(b,m,h)],le(l,h),cases(le(l,h),eq(b,0),len0MonoFixed,cases(le(l,h),eq(b,1),len1Mono,have(le(2,b),strict(1,b,pos(b),intro(mp(eq(b,1),'hyp',sym()))),lenGeneralMono))))
const lenPowBound=obtain(k,eq(l,s(k)),posPred(l,basePos(b,n,l)),readPower(b,k,q,change(t=>le(t,mul(b,n)),mul(q,b),p,sym(nextPower(b,k,q,p,'hyp',change(t=>P(b,t,p),l,s(k),'hyp','hyp'))),convert(mul(q,b),mul(b,n),mul(q,b),mul(n,b),times(q,n,b,b,baseLower(b,n,l,k,q,'hyp','hyp',sym()),refl(b))))))
lemma('scope_dl_pow_bound',[b,n,l,p],[le(2,b),neg(eq(n,0)),DL(b,n,l),P(b,l,p)],le(p,mul(b,n)),lenPowBound)
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_dl_')).map(([id,r])=>[id,r.formula,r.script])
