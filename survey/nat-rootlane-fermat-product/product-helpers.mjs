import {helpers as basic,F} from '../nat-fermat29/fermat-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,odd as O,sub as S,coprime as C} from '../../tools/graphs.mjs'
import {entry as E,divides as DVD} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse,addCan,factor} from '../../tools/divisibility.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
const [m,n,x,y,z,p,q,a,c,i,j,h,d,u,w,t,k,f,g,fa,fb,fc,fd,aa,bb,cc,dd]=vars('fpM fpN fpX fpY fpZ fpProd fpProdB fpCode fpStride fpI fpJ fpH fpDigit fpU fpW fpT fpK fpF fpG fpFA fpFB fpFC fpFD fpAA fpBB fpCC fpDD')
const fs=(n,f,a,p)=>[P(2,n,a),P(2,a,p),eq(f,s(p))]
const openF=(n,f,a,p,body,d='hyp')=>obtainAll([a,p],conj(...fs(n,f,a,p)),d,unpack(fs(n,f,a,p),'hyp',body))
const uniqueInner=samePower(2,n,fa,fc,'hyp','hyp')
const uniqueOuter=samePower(2,fc,fb,fd,change(t=>P(2,t,fb),fa,fc,uniqueInner,'hyp'),'hyp')
const unique=via(s(fb),'hyp',s(fd),congr(t,s(t),fb,fd,uniqueOuter),sym('hyp'))
lemma('scope_fermat_graph_unique',[n,f,g],[F(n,f),F(n,g)],eq(f,g),openF(n,f,fa,fb,openF(n,g,fc,fd,unique)))
const stepA=(n,f,g,p)=>apply('scope_fermat_succ',[n,f,g,p],['hyp','hyp','hyp'])
const oneLE=witness(s(x),via(add(x,2),'ring',sym('hyp')))
const zEq=addCan(z,s(x),1,via(f,subEq(f,1,z,oneLE,'hyp'),add(x,2),'hyp','ring'))
const factorStep=via(s(mul(z,z)),stepA(n,f,g,z),s(mul(s(x),s(x))),congr(t,s(mul(t,t)),z,s(x),zEq),add(mul(x,add(x,2)),2),'ring',congr(t,add(mul(x,t),2),add(x,2),f,sym('hyp')))
lemma('scope_fermat_factor_step',[n,f,g,x],[F(n,f),F(s(n),g),eq(f,add(x,2))],eq(g,add(mul(x,f),2)),obtain(z,S(f,1,z),use('sub_total',f,1),factorStep))
const Step=(a,c,n)=>every([j,u],impl(lt(j,n),E(a,c,j,u),ex(w,and(F(j,w),E(a,c,s(j),mul(w,u))))))
const gp=(n,p,a,c)=>[E(a,c,0,1),Step(a,c,n),E(a,c,n,p)]
export const G=(n,p)=>{const [a,c]=vars('fpA fpC');return exists([a,c],conj(...gp(n,p,a,c)))}
const openG=(n,p,a,c,body,d='hyp')=>obtainAll([a,c],conj(...gp(n,p,a,c)),d,unpack(gp(n,p,a,c),'hyp',body))
const At=i=>imp(le(i,n),every([u,w],impl(E(a,c,i,u),F(i,w),eq(w,add(u,2)))))
const base=intro(gens([x,y],intros(2,via(3,apply('scope_fermat_const_0',[y],['hyp']),add(1,2),'ring',congr(t,add(t,2),1,x,sym(sameEntry(a,c,0,x,1,'hyp','hyp')))))))
const oldRel=invoke([u,w],[E(a,c,i,u),F(i,w)],eq(w,add(u,2)),[h,d],['hyp','hyp'],mp(le(i,n),'hyp',weaken(i,n,'hyp')))
const step=invoke([j,u],[lt(j,n),E(a,c,j,u)],ex(w,and(F(j,w),E(a,c,s(j),mul(w,u)))),[i,h],['hyp','hyp'])
const recurrence=apply('scope_fermat_factor_step',[i,d,y,h],['hyp','hyp',oldRel])
const stepResult=via(add(mul(h,d),2),recurrence,add(mul(d,h),2),'ring',congr(t,add(t,2),mul(d,h),x,sameEntry(a,c,s(i),mul(d,h),x,'hyp','hyp')))
const advance=intro(gens([x,y],intros(2,obtain(h,E(a,c,i,h),readEntry(a,c,i),obtain(d,and(F(i,d),E(a,c,s(i),mul(d,h))),step,unpack([F(i,d),E(a,c,s(i),mul(d,h))],'hyp',stepResult))))))
const claim=have(all(i,At(i)),induct(i,base,advance),invoke([u,w],[E(a,c,n,u),F(n,w)],eq(w,add(u,2)),[p,f],['hyp','hyp'],mp(le(n,n),spec(j,At(j),n),refl(n))))
lemma('scope_fermat_prod_code',[n,p,f,a,c],[E(a,c,0,1),Step(a,c,n),E(a,c,n,p),F(n,f)],eq(f,add(p,2)),claim)
lemma('scope_fermat_prod_add_two',[n,p,f],[G(n,p),F(n,f)],eq(f,add(p,2)),openG(n,p,a,c,apply('scope_fermat_prod_code',[n,p,f,a,c],['hyp','hyp','hyp','hyp'])))
const prodAdd=apply('scope_fermat_prod_add_two',[n,p,f],['hyp','hyp'])
const subProof=subEq(f,2,z,weaken(2,f,apply('scope_fermat_lower',[n,f],['hyp'])),'hyp')
lemma('scope_fermat_prod_sub',[n,p,f,z],[G(n,p),F(n,f),S(f,2,z)],eq(p,z),addCan(p,z,2,via(add(p,2),'ring',f,sym(prodAdd),sym(subProof))))
const DAt=i=>imp(le(i,n),all(u,impl(E(a,c,i,u),lt(m,i),DVD(f,u))))
const db=intro(gen(x,intros(2,absurd(conflict(m,0,'hyp',zero(m))))))
const dIH=invoke([u],[E(a,c,i,u),lt(m,i)],DVD(f,u),[h],['hyp',strict(m,i,unsucc(m,i,'hyp'),'hyp')],mp(le(i,n),'hyp',weaken(i,n,'hyp')))
const fEq=apply('scope_fermat_graph_unique',[i,d,f],['hyp',change(t=>F(t,f),m,i,'hyp','hyp')])
const exactFactor=witness(h,via(mul(d,h),congr(t,mul(t,h),f,d,sym(fEq)),sameEntry(a,c,s(i),mul(d,h),x,'hyp','hyp')))
const previousFactor=factor(f,h,k,witness(mul(d,k),via(mul(d,mul(f,k)),'ring',mul(d,h),congr(t,mul(d,t),mul(f,k),h,'hyp'),sameEntry(a,c,s(i),mul(d,h),x,'hyp','hyp'))),dIH)
const dadv=intro(gen(x,intros(2,obtain(h,E(a,c,i,h),readEntry(a,c,i),obtain(d,and(F(i,d),E(a,c,s(i),mul(d,h))),step,unpack([F(i,d),E(a,c,s(i),mul(d,h))],'hyp',cases(DVD(f,x),eq(m,i),exactFactor,previousFactor)))))))
const dclaim=have(all(i,DAt(i)),induct(i,db,dadv),invoke([u],[E(a,c,n,u),lt(m,n)],DVD(f,u),[p],['hyp','hyp'],mp(le(n,n),spec(j,DAt(j),n),refl(n))))
lemma('scope_fermat_prod_div_code',[m,n,p,f,a,c],[lt(m,n),F(m,f),E(a,c,0,1),Step(a,c,n),E(a,c,n,p)],DVD(f,p),dclaim)
lemma('scope_fermat_prod_div',[m,n,p,f],[lt(m,n),F(m,f),G(n,p)],DVD(f,p),openG(n,p,a,c,apply('scope_fermat_prod_div_code',[m,n,p,f,a,c],['hyp','hyp','hyp','hyp','hyp'])))
const oddF=apply('scope_fermat_odd',[m,f],['hyp'])
const cTwo=reverse(C(f,2),O(f),use('nat_coprime_two_right',f),oddF)
const dvdP=apply('scope_fermat_prod_div',[m,n,p,f],['hyp','hyp','hyp'])
const cPlus=reverse(C(f,add(p,2)),C(f,2),apply('nat_coprime_add_iff_right',[f,p,2],[dvdP]),cTwo)
lemma('scope_fermat_coprime_order',[m,n,f,g,p],[lt(m,n),F(m,f),F(n,g),G(n,p)],C(f,g),change(t=>C(f,t),add(p,2),g,sym(apply('scope_fermat_prod_add_two',[n,p,g],['hyp','hyp'])),cPlus))
const revLt=strict(n,m,notLt(m,n,'hyp'),intro(mp(eq(m,n),'hyp',sym())))
lemma('scope_fermat_coprime_all',[m,n,f,g,p,q],[neg(eq(m,n)),F(m,f),F(n,g),G(m,p),G(n,q)],C(f,g),cases(C(f,g),lt(m,n),apply('scope_fermat_coprime_order',[m,n,f,g,q],['hyp','hyp','hyp','hyp']),apply('coprime_symm',[g,f],[apply('scope_fermat_coprime_order',[n,m,g,f,p],[revLt,'hyp','hyp','hyp'])])))
const fm=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
const ids=['beta_append','power_total','scope_fermat_prod_add_two','scope_fermat_prod_sub','scope_fermat_coprime_all']
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_fermat_product_bundle',[],[],conj(...ids.map(fm)),pack(ids.map(k=>use(k))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_fermat')).map(([id,r])=>[id,r.formula,r.script])
