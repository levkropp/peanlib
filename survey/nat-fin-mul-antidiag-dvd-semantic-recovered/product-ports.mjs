// First-order PA finite input product: arbitrary selected factor divides
// the entire finite product; nonzero product excludes a zero selected factor.
import '../../peanlib-release-cloud/tools/proofs.mjs'
import {entries,vars,s,mul,eq,lt,neg,imp,impl,and,all,every,gen,gens,intro,intros,mp,both,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases,request} from '../../peanlib-release-cloud/tools/calculus.mjs'
import {refl,zero,strict,unsucc,conflict,change} from '../../peanlib-release-cloud/tools/order.mjs'
import {entry,cells,divides as dvd} from '../../peanlib-release-cloud/tools/sequence.mjs'
import {sameEntry} from '../../peanlib-release-cloud/tools/entry.mjs'
import {product,peelProduct as peel} from '../../peanlib-release-cloud/tools/product.mjs'
import {factorLeft,factorRight} from '../../peanlib-release-cloud/tools/scaling.mjs'
import {writeFileSync} from 'node:fs'
const [a,b,n,z,i,x,p,y,j,v,w]=vars('input stride length prod selected value prior endpart j v w')
const P=cells(a,b),F=(n,z)=>product(P,n,z)
const target=n=>every([z,i,x],impl(F(n,z),lt(i,n),P(i,x),dvd(x,z)))
const base=gens([z,i,x],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))
const head=change(t=>dvd(t,mul(p,y)),y,x,sym(sameEntry(a,b,n,x,y,change(t=>P(t,x),i,n,'hyp','hyp'),'hyp')),factorRight(p,y))
const old=invoke([w,j,v],[F(n,w),lt(j,n),P(j,v)],dvd(v,w),[p,i,x],['hyp',strict(i,n,unsucc(i,n),'hyp'),'hyp'])
const tail=apply('dvd_trans',[x,p,mul(p,y)],[old,factorLeft(p,y)])
const next=change(t=>dvd(x,t),mul(p,y),z,sym(),cases(dvd(x,mul(p,y)),eq(i,n),head,tail))
const step=gens([z,i,x],intros(3,peel('array_product',[a,b],P,n,z,p,y,next,'hyp')))
lemma('antidiagonal_selected_divides',[a,b],[],all(n,target(n)),induct(n,base,step))
lemma('antidiagonal_factor_dvd',[a,b,n,z,i,x],[F(n,z),neg(eq(z,0)),lt(i,n),P(i,x)],dvd(x,z),invoke([w,j,v],[F(n,w),lt(j,n),P(j,v)],dvd(v,w),[z,i,x],[],use('antidiagonal_selected_divides',a,b,n)))
lemma('antidiagonal_factor_nonzero',[a,b,n,z,i,x],[F(n,z),neg(eq(z,0)),lt(i,n),P(i,x)],neg(eq(x,0)),
 intro(mp(eq(z,0),'hyp',apply('dvd_zero_left',[z],[change(t=>dvd(t,z),x,0,'hyp',apply('antidiagonal_factor_dvd',[a,b,n,z,i,x]))]))))
const app=entries.get('beta_append'),af=every(app.xs,impl(...app.hs,app.goal))
for(const tag of ['dvd','nonzero']){
 const id='antidiagonal_factor_'+tag,r=entries.get(id);
 lemma('antidiagonal_'+tag,[],[],and(af,every(r.xs,impl(...r.hs,r.goal))),both(use('beta_append'),use(id)))
 if(process.argv.slice(2).includes(tag))writeFileSync(tag+'-antidiag-plan.json',JSON.stringify(request('antidiagonal_'+tag))+'\n')
}
