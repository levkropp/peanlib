import {vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {appendCode,prefix,copyEntry} from '../tools/append.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
export function suffix(a,b,z,c,m,n){const [i,x]=vars('idx value');return every([i,x],impl(lt(i,n),entry(a,b,i,x),entry(z,c,add(m,i),x)))}
export const copySuffix=(a,b,z,c,m,n,j,x,p,q,d)=>{const [i,y]=vars('idx val');return invoke([i,y],[lt(i,n),entry(a,b,i,y)],entry(z,c,add(m,i),y),[j,x],[p,q],d)}
const [a,b,d,e,m,n,z,c,h,t,i,x,y]=vars('a b d e m n z c h t i x y')
const P=n=>exists([z,c],and(prefix(a,b,z,c,m),suffix(d,e,z,c,m,n)))
const base=witnesses([a,b],both(gens([i,x],intros(2,'hyp')),gens([i,x],intros(2,absurd(conflict(i,0,'hyp',zero(i)))))))
const old1=gens([i,x],intros(2,copyEntry(z,c,h,t,add(m,n),i,x,ltLe(i,m,add(m,n),'hyp',witness(n,'rfl')),copyEntry(a,b,z,c,m,i,x))))
const old2=have(lt(i,n),strict(i,n,unsucc(i,n)),copyEntry(z,c,h,t,add(m,n),add(m,i),x,change(r=>lt(add(m,i),r),add(n,m),add(m,n),'ring',change(r=>lt(r,add(n,m)),add(i,m),add(m,i),'ring',plusLt(i,n,m,m,'hyp',refl(m)))),copySuffix(d,e,z,c,m,n,i,x)))
const last=change(r=>entry(h,t,add(m,r),x),n,i,sym(),change(r=>entry(h,t,add(m,n),r),y,x,sameEntry(d,e,n,y,x,'hyp',change(r=>entry(d,e,r,x),i,n,'hyp','hyp')),'hyp'))
const new2=gens([i,x],intros(2,cases(entry(h,t,add(m,i),x),eq(i,n),last,old2)))
const step=obtainAll([z,c],and(prefix(a,b,z,c,m),suffix(d,e,z,c,m,n)),'hyp',unpack([prefix(a,b,z,c,m),suffix(d,e,z,c,m,n)],'hyp',obtain(y,entry(d,e,n,y),readEntry(d,e,n),appendCode(z,c,add(m,n),y,h,t,witnesses([h,t],both(old1,new2))))))
lemma('ack_concat_code',[a,b,d,e,m],[],all(n,P(n)),induct(n,base,step))
export const concatCode=(a,b,d,e,m,n,z,c,body)=>obtainAll([z,c],and(prefix(a,b,z,c,m),suffix(d,e,z,c,m,n)),use('ack_concat_code',a,b,d,e,m,n),unpack([prefix(a,b,z,c,m),suffix(d,e,z,c,m,n)],'hyp',body))
