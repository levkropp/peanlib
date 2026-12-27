// Arithmetic masked finite geometric sum: all masks and synchronized
// accumulator beta traces, all bases >= 2, strict bound by next power.
import '../../peanlib-release-cloud/tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,imp,impl,and,all,every,gen,gens,intro,intros,mp,both,obtain,via,sym,lemma,apply,use,have,invoke,spec,induct,request} from '../../peanlib-release-cloud/tools/calculus.mjs'
import {refl,zero,trans,plus,times,weaken,change,convert,plusLt,ltLe,posSucc} from '../../peanlib-release-cloud/tools/order.mjs'
import {entry as E} from '../../peanlib-release-cloud/tools/sequence.mjs'
import {readEntry,sameEntry} from '../../peanlib-release-cloud/tools/entry.mjs'
import {writeFileSync} from 'node:fs'
const [a,b,c,d,e,f,n,m,z,w,i,j,x,y,p,q,r,t,ii,xx,yy,rr]=vars('mask stride sum stride2 pow stride3 len base finalSum finalPow index j sumVal powVal prevSum prevPow bit t ii xx yy rr')
const B=(i,r)=>E(a,b,i,r),S=(i,x)=>E(c,d,i,x),P=(i,y)=>E(e,f,i,y)
const bounded=every([ii,rr],impl(lt(ii,n),B(ii,rr),le(rr,1)))
const powerStep=every([ii,yy],impl(lt(ii,n),P(ii,yy),P(s(ii),mul(m,yy))))
const sumStep=every([ii,xx,yy,rr],impl(lt(ii,n),S(ii,xx),P(ii,yy),B(ii,rr),S(s(ii),add(xx,mul(rr,yy)))))
const premise=[le(2,m),S(0,0),P(0,1),S(n,z),P(n,w),bounded,powerStep,sumStep]
const at=i=>every([x,y],impl(le(i,n),S(i,x),P(i,y),lt(x,y)))
const base=gens([x,y],intros(3,change(t=>lt(t,y),0,x,sym(sameEntry(c,d,0,x,0)),change(t=>lt(0,t),1,y,sym(sameEntry(e,f,0,y,1)),posSucc(0)))))
const ih=invoke([xx,yy],[le(i,n),S(i,xx),P(i,yy)],lt(xx,yy),[p,q],[weaken(i,n),'hyp','hyp'])
const bit=invoke([ii,rr],[lt(ii,n),B(ii,rr)],le(rr,1),[i,r])
const bitBound=convert(mul(r,q),q,mul(r,q),mul(1,q),times(r,1,q,q,bit,refl(q)))
const lhs=plusLt(p,q,mul(r,q),q,ih,bitBound)
const next=ltLe(add(p,mul(r,q)),add(q,q),mul(m,q),lhs,
  convert(add(q,q),mul(m,q),mul(2,q),mul(m,q),times(2,m,q,q,'hyp',refl(q))))
const sumNext=invoke([ii,xx,yy,rr],[lt(ii,n),S(ii,xx),P(ii,yy),B(ii,rr)],S(s(ii),add(xx,mul(rr,yy))),[i,p,q,r])
const powNext=invoke([ii,yy],[lt(ii,n),P(ii,yy)],P(s(ii),mul(m,yy)),[i,q])
const update=change(t=>lt(t,y),add(p,mul(r,q)),x,sameEntry(c,d,s(i),add(p,mul(r,q)),x,sumNext,'hyp'),
  change(t=>lt(add(p,mul(r,q)),t),mul(m,q),y,sameEntry(e,f,s(i),mul(m,q),y,powNext,'hyp'),next))
const step=gens([x,y],intros(3,obtain(p,S(i,p),readEntry(c,d,i),obtain(q,P(i,q),readEntry(e,f,i),obtain(r,B(i,r),readEntry(a,b,i),update)))))
lemma('masked_geometric_prefix',[a,b,c,d,e,f,n,m],premise.filter((_,i)=>i!==3&&i!==4),all(i,at(i)),induct(i,base,step))
lemma('masked_geometric_bound',[a,b,c,d,e,f,n,m,z,w],premise,lt(z,w),invoke([xx,yy],[le(n,n),S(n,xx),P(n,yy)],lt(xx,yy),[z,w],[refl(n),'hyp','hyp'],spec(i,at(i),n,apply('masked_geometric_prefix',[a,b,c,d,e,f,n,m],premise.filter((_,i)=>i!==3&&i!==4).map(_=>'hyp')))))
const app=entries.get('beta_append'),row=entries.get('masked_geometric_bound');
lemma('masked_geometric_bundle',[],[],and(every(app.xs,impl(...app.hs,app.goal)),every(row.xs,impl(...row.hs,row.goal))),both(use('beta_append'),use('masked_geometric_bound')))
if(process.argv.includes('--write'))writeFileSync('masked-geometric-plan.json',JSON.stringify(request('masked_geometric_bundle'))+'\n')
