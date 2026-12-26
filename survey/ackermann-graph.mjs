import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {prefix,copyEntry} from '../tools/append.mjs'
import {suffix,concatCode} from './ackermann-concat.mjs'
import {slots,row,copyRow,backRow,suffixRow,suffixBack,appendRow,rowUnique} from './ackermann-rows.mjs'
const [a,b,c,d,e,f,g,h,N,M,i,j,p,k,m,n,z,x,y,u,w,t]=vars('a b c d e f g h N M i j p k m n z x y u w t')
export function back(A,B,i,m,n,z){const j=v('j');return ex(j,and(lt(j,i),row(A,B,j,m,n,z)))}
export function stepPair(A,B,i,m,p,k,z){const t=v('mid');return ex(t,and(back(A,B,i,m,k,t),back(A,B,i,p,t,z)))}
export function ruleParts(A,B,i,m,n,z){const [p,k]=vars('p k');return [imp(eq(m,0),eq(z,s(n))),all(p,impl(eq(m,s(p)),eq(n,0),back(A,B,i,p,1,z))),every([p,k],impl(eq(m,s(p)),eq(n,s(k)),stepPair(A,B,i,m,p,k,z)))]}
export const rule=(A,B,i,m,n,z)=>conj(...ruleParts(A,B,i,m,n,z))
export function valid(A,B,N){const [i,m,n,z]=vars('i m n z');return every([i,m,n,z],impl(lt(i,N),row(A,B,i,m,n,z),rule(A,B,i,m,n,z)))}
export function graph(m,n,z){const [A,B,N]=vars('code stride root');return exists([A,B,N],and(valid(A,B,s(N)),row(A,B,N,m,n,z)))}
export function unpackGraph(m,n,z,A,B,N,proof,body){return obtainAll([A,B,N],and(valid(A,B,s(N)),row(A,B,N,m,n,z)),proof,unpack([valid(A,B,s(N)),row(A,B,N,m,n,z)],'hyp',body))}
export function validAt(A,B,N,i,m,n,z,bound,r,proof){const [j,x,y,w]=vars('j x y w');return invoke([j,x,y,w],[lt(j,N),row(A,B,j,x,y,w)],rule(A,B,j,x,y,w),[i,m,n,z],[bound,r],proof)}
const ruleZero=(A,B,i,m,n,z,pr,e)=>mp(eq(m,0),left(and(...ruleParts(A,B,i,m,n,z).slice(1)),pr),e)
const ruleSZ=(A,B,i,m,n,z,p,pr,e1,e2)=>{const q=v('q');return invoke([q],[eq(m,s(q)),eq(n,0)],back(A,B,i,q,1,z),[p],[e1,e2],left(ruleParts(A,B,i,m,n,z)[2],right(ruleParts(A,B,i,m,n,z)[0],pr)))}
const ruleSS=(A,B,i,m,n,z,p,k,pr,e1,e2)=>{const [q,l]=vars('q l');return invoke([q,l],[eq(m,s(q)),eq(n,s(l))],stepPair(A,B,i,m,q,l,z),[p,k],[e1,e2],right(ruleParts(A,B,i,m,n,z)[1],right(ruleParts(A,B,i,m,n,z)[0],pr)))}
const shiftLt=(x,y,N,proof)=>change(r=>lt(add(N,x),r),add(y,N),add(N,y),'ring',change(r=>lt(r,add(y,N)),add(x,N),add(N,x),'ring',plusLt(x,y,N,N,proof,refl(N))))
const succNeZero=(p,e)=>mp(eq(0,s(p)),ne(0,s(p),posSucc(p)),sym(e))
lemma('ack_succ_inj',[m,p],[eq(s(m),s(p))],eq(m,p),eqLE(m,p,unsucc(m,p,fromEq(s(m),s(p),'hyp')),unsucc(p,m,fromEq(s(p),s(m),sym()))))
const succInj=(a,b,e)=>apply('ack_succ_inj',[a,b],[e])
lemma('ack_back_prefix',[a,b,c,d,N,i,m,n,z],[prefix(a,b,c,d,slots(N)),le(i,N),back(a,b,i,m,n,z)],back(c,d,i,m,n,z),
 obtain(j,and(lt(j,i),row(a,b,j,m,n,z)),'hyp',unpack([lt(j,i),row(a,b,j,m,n,z)],'hyp',witness(j,both('hyp',copyRow(a,b,c,d,N,j,m,n,z,undefined,ltLe(j,i,N)))))))
lemma('ack_back_suffix',[a,b,c,d,N,M,i,m,n,z],[suffix(a,b,c,d,slots(N),slots(M)),le(i,M),back(a,b,i,m,n,z)],back(c,d,add(N,i),m,n,z),
 obtain(j,and(lt(j,i),row(a,b,j,m,n,z)),'hyp',unpack([lt(j,i),row(a,b,j,m,n,z)],'hyp',witness(add(N,j),both(shiftLt(j,i,N,'hyp'),suffixRow(a,b,c,d,N,M,j,m,n,z,undefined,ltLe(j,i,M)))))))
const bp=(A,B,C,D,N,i,m,n,z,proof)=>apply('ack_back_prefix',[A,B,C,D,N,i,m,n,z],[undefined,undefined,proof])
const bs=(A,B,C,D,N,M,i,m,n,z,proof)=>apply('ack_back_suffix',[A,B,C,D,N,M,i,m,n,z],[undefined,undefined,proof])
function transferRule(BK,A,B,C,D,i,I,m,n,z){return pack(
 intro(ruleZero(A,B,i,m,n,z,undefined,'hyp')),
 gen(p,intros(2,BK(p,1,z,ruleSZ(A,B,i,m,n,z,p,undefined,'hyp','hyp')))),
 gens([p,k],intros(2,obtain(t,and(back(A,B,i,m,k,t),back(A,B,i,p,t,z)),ruleSS(A,B,i,m,n,z,p,k,undefined,'hyp','hyp'),
 unpack([back(A,B,i,m,k,t),back(A,B,i,p,t,z)],'hyp',witness(t,both(BK(m,k,t,'hyp'),BK(p,t,z,'hyp'))))))))}
lemma('ack_rule_prefix',[a,b,c,d,N,i,m,n,z],[prefix(a,b,c,d,slots(N)),le(i,N),rule(a,b,i,m,n,z)],rule(c,d,i,m,n,z),
 transferRule((x,y,w,pr)=>bp(a,b,c,d,N,i,x,y,w,pr),a,b,c,d,i,i,m,n,z))
lemma('ack_rule_suffix',[a,b,c,d,N,M,i,m,n,z],[suffix(a,b,c,d,slots(N),slots(M)),le(i,M),rule(a,b,i,m,n,z)],rule(c,d,add(N,i),m,n,z),
 transferRule((x,y,w,pr)=>bs(a,b,c,d,N,M,i,x,y,w,pr),a,b,c,d,i,add(N,i),m,n,z))
lemma('ack_valid_prefix',[a,b,c,d,N],[prefix(a,b,c,d,slots(N)),valid(a,b,N)],valid(c,d,N),
 gens([i,m,n,z],intros(2,apply('ack_rule_prefix',[a,b,c,d,N,i,m,n,z],[undefined,weaken(i,N),validAt(a,b,N,i,m,n,z,'hyp',backRow(a,b,c,d,N,i,m,n,z))]))))
const rOld=apply('ack_rule_prefix',[a,b,e,f,N,i,m,n,z],[undefined,weaken(i,N),validAt(a,b,N,i,m,n,z,'hyp',backRow(a,b,e,f,N,i,m,n,z))])
const offsetBound=cancelLt(j,M,N,change(r=>lt(add(j,N),r),add(N,M),add(M,N),'ring',change(r=>lt(r,add(N,M)),i,add(j,N),via(add(N,j),sym(),'ring'),'hyp')))
const shiftedRow=change(r=>row(e,f,r,m,n,z),i,add(N,j),sym(),'hyp')
const newRule=apply('ack_rule_suffix',[c,d,e,f,N,M,j,m,n,z],[undefined,weaken(j,M),validAt(c,d,M,j,m,n,z,'hyp',suffixBack(c,d,e,f,N,M,j,m,n,z,undefined,'hyp',shiftedRow))])
const rNew=obtain(j,eq(add(N,j),i),notLt(i,N),have(lt(j,M),offsetBound,change(r=>rule(e,f,r,m,n,z),add(N,j),i,'hyp',newRule)))
lemma('ack_valid_concat',[a,b,c,d,e,f,N,M],[prefix(a,b,e,f,slots(N)),suffix(c,d,e,f,slots(N),slots(M)),valid(a,b,N),valid(c,d,M)],valid(e,f,add(N,M)),
 gens([i,m,n,z],intros(2,cases(rule(e,f,i,m,n,z),lt(i,N),rOld,rNew))))
// Existing table rule validity plus one new root.
const rootRule=(A,B,N,m,n,z,M1,N1,Z1)=>unpack([eq(m,M1),eq(n,N1),eq(z,Z1)],rowUnique(A,B,N,m,n,z,M1,N1,Z1),
 change(q=>rule(A,B,N,M1,N1,q),Z1,z,sym(),change(q=>rule(A,B,N,M1,q,Z1),N1,n,sym(),change(q=>rule(A,B,N,q,n,z),M1,m,sym(),'hyp'))))
const [rm,rn,rz]=vars('rm rn rz')
const newAt=have(row(c,d,N,m,n,z),change(q=>row(c,d,q,m,n,z),i,N,'hyp','hyp'),unpack([eq(m,rm),eq(n,rn),eq(z,rz)],rowUnique(c,d,N,m,n,z,rm,rn,rz),
 change(q=>rule(c,d,i,m,n,q),rz,z,sym(),change(q=>rule(c,d,i,m,q,rz),rn,n,sym(),change(q=>rule(c,d,i,q,rn,rz),rm,m,sym(),change(q=>rule(c,d,q,rm,rn,rz),N,i,sym(),'hyp'))))))
const priorAt=have(lt(i,N),strict(i,N,unsucc(i,N)),apply('ack_rule_prefix',[a,b,c,d,N,i,m,n,z],[undefined,weaken(i,N),validAt(a,b,N,i,m,n,z,'hyp',backRow(a,b,c,d,N,i,m,n,z))]))
lemma('ack_valid_append',[a,b,c,d,N,rm,rn,rz],[prefix(a,b,c,d,slots(N)),valid(a,b,N),row(c,d,N,rm,rn,rz),rule(c,d,N,rm,rn,rz)],valid(c,d,s(N)),
 gens([i,m,n,z],intros(2,cases(rule(c,d,i,m,n,z),eq(i,N),newAt,priorAt))))
// Truncating validity proves a graph at any earlier certified row.
lemma('ack_graph_at',[a,b,N,i,m,n,z],[valid(a,b,N),lt(i,N),row(a,b,i,m,n,z)],graph(m,n,z),
 witnesses([a,b,i],both(gens([j,x,y,w],intros(2,validAt(a,b,N,j,x,y,w,ltLe(j,s(i),N)))), 'hyp')))
const graphAt=(A,B,N,i,m,n,z,p,q,r)=>apply('ack_graph_at',[A,B,N,i,m,n,z],[p,q,r])
const backGraph=(A,B,N,i,m,n,z,pr)=>obtain(j,and(lt(j,i),row(A,B,j,m,n,z)),pr,unpack([lt(j,i),row(A,B,j,m,n,z)],'hyp',graphAt(A,B,N,j,m,n,z,undefined,ltLe(j,i,N,'hyp',use('le_succ',i)))))
// Trace inversion, using a bounded earlier index and no host recursion.
lemma('ack_at_zero',[n,z],[graph(0,n,z)],eq(z,s(n)),unpackGraph(0,n,z,a,b,N,'hyp',ruleZero(a,b,N,0,n,z,validAt(a,b,s(N),N,0,n,z,refl(s(N))), 'rfl')))
lemma('ack_at_succ_zero',[m,z],[graph(s(m),0,z)],graph(m,1,z),unpackGraph(s(m),0,z,a,b,N,'hyp',
 backGraph(a,b,s(N),N,m,1,z,ruleSZ(a,b,N,s(m),0,z,m,validAt(a,b,s(N),N,s(m),0,z,refl(s(N))), 'rfl','rfl'))))
lemma('ack_at_succ_succ',[m,n,z],[graph(s(m),s(n),z)],ex(t,and(graph(s(m),n,t),graph(m,t,z))),
 unpackGraph(s(m),s(n),z,a,b,N,'hyp',obtain(t,and(back(a,b,N,s(m),n,t),back(a,b,N,m,t,z)),
 ruleSS(a,b,N,s(m),s(n),z,m,n,validAt(a,b,s(N),N,s(m),s(n),z,refl(s(N))),'rfl','rfl'),
 unpack([back(a,b,N,s(m),n,t),back(a,b,N,m,t,z)],'hyp',witness(t,both(backGraph(a,b,s(N),N,s(m),n,t,'hyp'),backGraph(a,b,s(N),N,m,t,z,'hyp')))))))

// Append a certified row of each of the three recursion cases.
const noSuccZero=(q)=>absurd(succNeZero(q,'hyp'))
const zeroRule=(A,B,N,n)=>pack(intro('rfl'),gen(p,intros(2,absurd(mp(eq(0,s(p)),ne(0,s(p),posSucc(p)))))),gens([p,k],intros(2,absurd(mp(eq(0,s(p)),ne(0,s(p),posSucc(p)))))))
const szRule=(A,B,N,m,z)=>pack(intro(noSuccZero(m)),gen(p,intros(2,change(q=>back(A,B,N,q,1,z),m,p,succInj(m,p,'hyp'),'hyp'))),
 gens([p,k],intros(2,absurd(mp(eq(0,s(k)),ne(0,s(k),posSucc(k)))))))
const ssRule=(A,B,N,m,n,z)=>pack(intro(noSuccZero(m)),gen(p,intros(2,noSuccZero(n))),
 gens([p,k],intros(2,change(q=>stepPair(A,B,N,s(m),p,q,z),n,k,succInj(n,k,'hyp'),change(q=>stepPair(A,B,N,s(m),q,n,z),m,p,succInj(m,p,'hyp'),'hyp')))))
lemma('ack_valid_empty',[a,b],[],valid(a,b,0),gens([i,m,n,z],intros(2,absurd(conflict(i,0,'hyp',zero(i))))))
const rootResult=(A,B,C,D,N,m,n,z)=>witnesses([C,D,N],both(apply('ack_valid_append',[A,B,C,D,N,m,n,z]),'hyp'))
lemma('ack_start',[n],[],graph(0,n,s(n)),
 appendRow(0,0,0,0,n,s(n),a,b,have(valid(0,0,0),use('ack_valid_empty',0,0),have(rule(a,b,0,0,n,s(n)),zeroRule(a,b,0,n),rootResult(0,0,a,b,0,0,n,s(n))))))
lemma('ack_step_zero',[m,z],[graph(m,1,z)],graph(s(m),0,z),
 unpackGraph(m,1,z,a,b,N,'hyp',
 appendRow(a,b,s(N),s(m),0,z,c,d,
 have(back(c,d,s(N),m,1,z),witness(N,both(refl(s(N)),copyRow(a,b,c,d,s(N),N,m,1,z,undefined,refl(s(N))))),
 have(rule(c,d,s(N),s(m),0,z),szRule(c,d,s(N),m,z),rootResult(a,b,c,d,s(N),s(m),0,z))))))
const L=add(s(N),s(M))
const root1Bound=ltLe(N,s(N),L,refl(s(N)),witness(s(M),'rfl'))
const root2Bound=shiftLt(M,s(M),s(N),refl(s(M)))
const root1=copyRow(a,b,e,f,s(N),N,s(m),n,t,undefined,refl(s(N)))
const root2=suffixRow(c,d,e,f,s(N),s(M),M,m,t,z,undefined,refl(s(M)))
const mergedValid=apply('ack_valid_concat',[a,b,c,d,e,f,s(N),s(M)])
const children=and(back(g,h,L,s(m),n,t),back(g,h,L,m,t,z))
const childProof=both(witness(N,both(root1Bound,copyRow(e,f,g,h,L,N,s(m),n,t,undefined,root1Bound,'hyp'))),
 witness(add(s(N),M),both(root2Bound,copyRow(e,f,g,h,L,add(s(N),M),m,t,z,undefined,root2Bound,'hyp'))))
const resultAppend=appendRow(e,f,L,s(m),s(n),z,g,h,have(children,childProof,
 have(stepPair(g,h,L,s(m),m,n,z),witness(t,'hyp'),have(rule(g,h,L,s(m),s(n),z),ssRule(g,h,L,m,n,z),rootResult(e,f,g,h,L,s(m),s(n),z)))))
lemma('ack_step_succ',[m,n,t,z],[graph(s(m),n,t),graph(m,t,z)],graph(s(m),s(n),z),
 unpackGraph(s(m),n,t,a,b,N,'hyp',unpackGraph(m,t,z,c,d,M,'hyp',
 concatCode(a,b,c,d,slots(s(N)),slots(s(M)),e,f,
 have(valid(e,f,L),mergedValid,have(row(e,f,N,s(m),n,t),root1,have(row(e,f,add(s(N),M),m,t,z),root2,resultAppend)))))))
export const total=m=>{const [i,x]=vars('arg result');return all(i,ex(x,graph(m,i,x)))}
const readTotal=(m,n,pr)=>{const [i,x]=vars('arg value');return spec(i,ex(x,graph(m,i,x)),n,pr)}
const baseTotal=gen(n,witness(s(n),use('ack_start',n)))
const startTotal=obtain(z,graph(m,1,z),readTotal(m,1),witness(z,apply('ack_step_zero',[m,z])))
const stepTotal=obtain(t,graph(s(m),n,t),'hyp',obtain(z,graph(m,t,z),readTotal(m,t),witness(z,apply('ack_step_succ',[m,n,t,z]))))
lemma('ack_total',[],[],all(m,total(m)),induct(m,baseTotal,induct(n,startTotal,stepTotal)))
export const uniqueAt=(m,n)=>{const [x,y]=vars('x y');return every([x,y],impl(graph(m,n,x),graph(m,n,y),eq(x,y)))}
export const uniqueRow=m=>{const n=v('n');return all(n,uniqueAt(m,n))}
const useUnique=(m,n,x,y,pr,p1,p2)=>{const [u,w]=vars('u w');return invoke([u,w],[graph(m,n,u),graph(m,n,w)],eq(u,w),[x,y],[p1,p2],pr)}
const useUniqueRow=(m,n,x,y,p1,p2)=>{const j=v('j');return useUnique(m,n,x,y,spec(j,uniqueAt(m,j),n),p1,p2)}
const uniq=(d)=>gens([x,y],intros(2,d))
const baseUnique=gen(n,uniq(via(s(n),apply('ack_at_zero',[n,x]),sym(apply('ack_at_zero',[n,y])))))
const startUnique=uniq(useUniqueRow(m,1,x,y,apply('ack_at_succ_zero',[m,x]),apply('ack_at_succ_zero',[m,y])))
const unroll=(z,t,body)=>obtain(t,and(graph(s(m),n,t),graph(m,t,z)),apply('ack_at_succ_succ',[m,n,z]),unpack([graph(s(m),n,t),graph(m,t,z)],'hyp',body))
const stepUnique=uniq(unroll(x,t,unroll(y,w,have(eq(t,w),useUnique(s(m),n,t,w,undefined,'hyp','hyp'),useUniqueRow(m,t,x,y,'hyp',change(q=>graph(m,q,y),w,t,sym(),'hyp'))))))
lemma('ack_unique',[],[],all(m,uniqueRow(m)),induct(m,baseUnique,induct(n,startUnique,stepUnique)))
