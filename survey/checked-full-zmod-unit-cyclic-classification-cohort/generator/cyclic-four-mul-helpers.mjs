import '../tools/proofs.mjs'
import './cyclic-multiple-eight-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt,opposite,prev,posPred} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,even as E,odd as O} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {forward,reverse,pos,iff} from '../tools/divisibility.mjs'
import {cProduct} from '../tools/totient-period.mjs'
const [n,k,t,g,h,x,e,z,q,y,A,B]=vars('n half predecessor generator inverse unit exponent pow q y A B')
const mod=mul(4,n),evmod=mul(8,s(t))
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));
const nc=(m,g,h)=>ex(x,and(U(m,x,x),every([e,z],and(impl(P(g,e,z),M(m,z,x),'bot'),impl(P(h,e,z),M(m,z,x),'bot')))))
const kNZ=intro(mp(eq(n,0),'hyp',via(add(k,k),'hyp',add(0,0),'ring','ring')))
const eqMod=via(mul(4,add(k,k)),congr(q,mul(4,q),n,add(k,k)),mul(8,k),'ring',congr(q,mul(8,q),k,s(t)))
const evProof=obtain(k,eq(n,add(k,k)),'hyp',have(neg(eq(k,0)),intro(mp(eq(n,0),'hyp',via(add(k,k),'hyp',add(0,k),congr(q,add(q,k),k,0),add(0,0),congr(q,add(0,q),k,0),'ring'))),obtain(t,eq(k,s(t)),prev(k),change(q=>nc(q,g,h),evmod,mod,sym(eqMod),apply('scope_cyclic_multiple_eight_obstruction',[t,g,h],[change(q=>U(q,g,h),mod,evmod,eqMod,'hyp')])))))
const cpTwo=reverse(C(2,n),O(n),use('nat_coprime_two_left',n),'hyp')
const cp4=change(q=>C(q,n),mul(2,2),4,'ring',cProduct(2,2,n,cpTwo,cpTwo))
const oddProof=invoke([A,B],[U(mod,A,B)],nc(mod,A,B),[g,h],['hyp'],apply('scope_cyclic_product_obstruction',[4,n],[witness(1,'ring'),apply('cyclic_odd_gt_two',[n]),cp4]))
const goal=nc(mod,g,h)
lemma('scope_cyclic_four_mul_obstruction',[n,g,h],[neg(eq(n,0)),neg(eq(n,1)),U(mod,g,h)],goal,cases(goal,O(n),oddProof,have(E(n),forward(neg(O(n)),E(n),use('nat_not_odd_iff_even',n),'hyp'),evProof))) // replace with direct PA logical branches below
import {readFileSync} from 'node:fs'
import {lower,entries} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const lift=(t,env=[])=>{if(Array.isArray(t)){if(t[0]==='v')return env[t[1]];if(t[0]==='all'||t[0]==='ex'){const q=v('binder');return (t[0]==='all'?all:ex)(q,lift(t[1],[q,...env]))}return t.map(a=>lift(a,env))}return t}
const zeroCert=lift(JSON.parse(readFileSync('.work/zmod-cyclic-zero-checked/task.json'))[1]);
const fixedRaw=JSON.parse(readFileSync('.work/zmod-cyclic-fixed-checked/task.json'))[1];
const fixedCert=lift(fixedRaw);const fx1=lift(fixedRaw[1]),fx2=lift(fixedRaw[2][1]),fx4=lift(fixedRaw[2][2][1]),fx8=lift(fixedRaw[2][2][2]);
const full=(name)=>{const q=entries.get(name);return every(q.xs,impl(...q.hs,q.goal))}
const negCert=lift(lower(full('scope_cyclic_four_mul_obstruction')))
const Reach=(m,g,h,x)=>{const [k,z]=vars('exponent value');return exists([k,z],either(and(P(g,k,z),M(m,z,x)),and(P(h,k,z),M(m,z,x))))}
const Cyc=(m)=>{const [g,h,x,y]=vars('generator inverse unit unitInverse');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),Reach(m,g,h,x)))))}
const NC=(m)=>{const [g,h]=vars('generator inverse');return every([g,h],imp(U(m,g,h),nc(m,g,h)))}
const fullGraph=m=>either(and(eq(m,0),zeroCert),and(neg(eq(m,0)),Cyc(m)))
const ncNeg=(m,g,h)=>{const [a,b]=vars('unit exponent');return every([a,b],and(impl(P(g,a,b),M(m,b,x),'bot'),impl(P(h,a,b),M(m,b,x),'bot')))}
const both2=(m,g,h,x)=>{const [a,b]=vars('index value');return every([a,b],and(impl(P(g,a,b),M(m,b,x),'bot'),impl(P(h,a,b),M(m,b,x),'bot')))}
const genLaw=(m,g,h)=>{const [a,b]=vars('unit inverse');return every([a,b],imp(U(m,a,b),Reach(m,g,h,a)))}
const gside=(m,g,h,k,z,x)=>and(P(g,k,z),M(m,z,x))
const hside=(m,g,h,k,z,x)=>and(P(h,k,z),M(m,z,x))
const badPair=(m,g,h,k,z,x)=>{const [u,v]=vars('badExponent badValue');return invoke([u,v],[],and(impl(P(g,u,v),M(m,v,x),'bot'),impl(P(h,u,v),M(m,v,x),'bot')),[k,z],[],'hyp')}
const badg=(m,g,h,k,z,x)=>mp(M(m,z,x),mp(P(g,k,z),left(impl(P(h,k,z),M(m,z,x),'bot'),badPair(m,g,h,k,z,x)),left(M(m,z,x),'hyp')),right(P(g,k,z),'hyp'))
const badh=(m,g,h,k,z,x)=>mp(M(m,z,x),mp(P(h,k,z),right(impl(P(g,k,z),M(m,z,x),'bot'),badPair(m,g,h,k,z,x)),left(M(m,z,x),'hyp')),right(P(h,k,z),'hyp'))
const [M0,G,H,X,V,W]=vars('mod gen inv unit exp val')
const reachPair=either(gside(M0,G,H,V,W,X),hside(M0,G,H,V,W,X))
const impossible=cases('bot',gside(M0,G,H,V,W,X),badg(M0,G,H,V,W,X),have(hside(M0,G,H,V,W,X),mp(neg(gside(M0,G,H,V,W,X)),'hyp','hyp'),badh(M0,G,H,V,W,X)))
const [G0,H0]=vars('freshGen freshInv');const ncc=obtainAll([G,H],and(U(M0,G,H),genLaw(M0,G,H)),'hyp',unpack([U(M0,G,H),genLaw(M0,G,H)],'hyp',obtain(X,and(U(M0,X,X),both2(M0,G,H,X)),invoke([G0,H0],[U(M0,G0,H0)],nc(M0,G0,H0),[G,H],['hyp'],'hyp'),unpack([U(M0,X,X),both2(M0,G,H,X)],'hyp',obtainAll([V,W],reachPair,invoke([A,B],[U(M0,A,B)],Reach(M0,G,H,A),[X,X],['hyp'],'hyp'),impossible)))))
lemma('cyclic_no_graph',[M0],[NC(M0)],neg(Cyc(M0)),intro(ncc))
// Extract the 4-unit generator from the exact prior fixed certificate.
const pos4=(x)=>{const [k,z]=vars('exponent power');return exists([k,z],conj(lt(k,2),P(3,k,z),M(4,z,x)))}
const fixed4=left(fx8,right(fx2,right(fx1,'hyp')))
const fixed4Law=every([A,B],imp(U(4,A,B),pos4(A)))
const to4=obtainAll([k,z],conj(lt(k,2),P(3,k,z),M(4,z,x)),invoke([A,B],[U(4,A,B)],pos4(A),[x,y],['hyp'],right(U(4,3,3),fixed4)),unpack([lt(k,2),P(3,k,z),M(4,z,x)],'hyp',witnesses([k,z],intro(absurd(mp(and(P(3,k,z),M(4,z,x)),'hyp',both('hyp','hyp')))))))
const cyc4=witnesses([3,3],both(left(fixed4Law,fixed4),gens([x,y],intro(to4))))
lemma('cyclic_fixed_four_graph',[],[fixedCert],Cyc(4),cyc4)
const small=either(eq(n,0),eq(n,1)),posMod=posMul(4,n,witness(3,'ring'),pos(n,'hyp'))
const noMod0=intro(mp(eq(0,mod),ne(0,mod,posMod),sym()))
const graphNoA=intro(mp(eq(mod,0),noMod0,left(zeroCert,'hyp')))
const C0=v('lastUnit');const negAt=gens([g,h],intro(invoke([A,B,C0],[neg(eq(A,0)),neg(eq(A,1)),U(mul(4,A),B,C0)],nc(mul(4,A),B,C0),[n,g,h],['hyp','hyp','hyp'],'hyp')))
const impossibleGraph=absurd(mp(Cyc(mod),apply('cyclic_no_graph',[mod],[negAt]),right(neg(eq(mod,0)),mp(neg(and(eq(mod,0),zeroCert)),'hyp',graphNoA))))
const toSmall=cases(small,eq(n,0),intro(absurd(mp(eq(n,0),'hyp','hyp'))),cases(small,eq(n,1),intro('hyp'),impossibleGraph))
lemma('cyclic_four_graph_to_small',[n],[negCert,fullGraph(mod)],small,toSmall)
const graph0=intro(absurd(mp(and(eq(0,0),zeroCert),'hyp',both('rfl','hyp'))))
const graph4=intro(both(intro(mp(eq(0,4),ne(0,4,witness(3,'ring')),sym())),apply('cyclic_fixed_four_graph',[])))
const from0=change(q=>fullGraph(q),0,mod,via(mul(4,0),'ring',congr(t,mul(4,t),0,n,sym())),graph0)
const from1=change(q=>fullGraph(q),4,mod,via(mul(4,1),'ring',congr(t,mul(4,t),1,n,sym())),graph4)
const fromSmall=cases(fullGraph(mod),eq(n,0),from0,have(eq(n,1),mp(neg(eq(n,0)),'hyp','hyp'),from1))
lemma('cyclic_four_graph_from_small',[n],[zeroCert,fixedCert,small],fullGraph(mod),fromSmall)
lemma('scope_cyclic_four_mul_full',[n],[zeroCert,fixedCert,negCert],iff(fullGraph(mod),small),both(intro(apply('cyclic_four_graph_to_small',[n])),intro(apply('cyclic_four_graph_from_small',[n]))))
lemma('scope_cyclic_four_mul_terminal',[],[zeroCert,fixedCert,negCert],all(n,iff(fullGraph(mod),small)),gen(n,apply('scope_cyclic_four_mul_full',[n])))
