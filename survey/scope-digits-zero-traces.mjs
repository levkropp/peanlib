import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,replace,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,plusLt,ltLe,posSucc,strict,unsucc,conflict,trans,eqLE} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {quotient as Q,remainder as R} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [b,x,y,q,r]=vars('base digit tail quotient remainder')
const n=add(x,mul(b,y))
const dq=apply('division_quotient',[n,b,y,x],[both('hyp','ring')])
const dr=apply('division_remainder',[n,b,y,x],[both('hyp','ring')])
lemma('scope_digits_add',[b,x,y,q,r],[lt(x,b),Q(n,b,q),R(n,b,r)],and(eq(q,y),eq(r,x)),both(apply('quotient_unique',[n,b,q,y],['hyp',dq]),apply('remainder_unique',[n,b,r,x],['hyp',dr])))
const dqs=apply('division_quotient',[x,b,0,x],[both('hyp','ring')])
const drs=apply('division_remainder',[x,b,0,x],[both('hyp','ring')])
lemma('scope_digits_small',[b,x,q,r],[lt(x,b),Q(x,b,q),R(x,b,r)],and(eq(q,0),eq(r,x)),both(apply('quotient_unique',[x,b,q,0],['hyp',dqs]),apply('remainder_unique',[x,b,r,x],['hyp',drs])))

const append=entries.get('beta_append'),appendFormula=every(append.xs,impl(...append.hs,append.goal))
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function bundled(id,claims){function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}return lemma(id,[],[],conj(appendFormula,...claims.map(formula)),pack([use('beta_append'),...claims.map(k=>use(k))]))}
const [a,c,d,e,l,i,j,u,vv,h,k,end1,end2,dig,next,uu,ww]=vars('code1 stride1 code2 stride2 length index j current1 current2 prev1 prev2 end1 end2 digit next inst1 inst2')
const step=every([i,u,vv],impl(lt(i,l),E(a,c,i,u),E(d,e,i,vv),exists([dig,next],conj(Q(next,b,vv),R(next,b,dig),E(a,c,s(i),add(dig,mul(b,u))),E(d,e,s(i),next)))))
const at=i=>imp(le(i,l),every([u,vv],impl(E(a,c,i,u),E(d,e,i,vv),eq(u,vv))))
const base=intro(gens([u,vv],intros(2,via(0,sameEntry(a,c,0,u,0),sym(sameEntry(d,e,0,vv,0))))))
const ih=invoke([uu,ww],[E(a,c,i,uu),E(d,e,i,ww)],eq(uu,ww),[h,k],[],mp(le(i,l),'hyp',weaken(i,l)))
const nextF=add(dig,mul(b,h))
const parts=[Q(next,b,k),R(next,b,dig),E(a,c,s(i),nextF),E(d,e,s(i),next)]
const sel=invoke([j,uu,ww],[lt(j,l),E(a,c,j,uu),E(d,e,j,ww)],exists([dig,next],conj(Q(next,b,ww),R(next,b,dig),E(a,c,s(j),add(dig,mul(b,uu))),E(d,e,s(j),next))),[i,h,k])
const nextEq=via(nextF,sameEntry(a,c,s(i),u,nextF),add(dig,mul(b,k)),rw(h,k,ih),add(mul(b,k),dig),'ring',next,apply('quot_rem_identity',[next,b,k,dig]),sameEntry(d,e,s(i),next,vv))
const advance=intro(gens([u,vv],intros(2,obtain(h,E(a,c,i,h),readEntry(a,c,i),obtain(k,E(d,e,i,k),readEntry(d,e,i),obtainAll([dig,next],conj(...parts),sel,unpack(parts,'hyp',nextEq)))))))
const claim=have(all(i,at(i)),induct(i,base,advance),invoke([u,vv],[E(a,c,l,u),E(d,e,l,vv)],eq(u,vv),[end1,end2],[],mp(le(l,l),spec(j,at(j),l),refl(l))))
lemma('digits_reverse_quotient_trace',[a,c,d,e,l,b,end1,end2],[E(a,c,0,0),E(d,e,0,0),E(a,c,l,end1),E(d,e,l,end2),step],eq(end1,end2),claim)
const stepOne=every([i,u],impl(lt(i,l),E(a,c,i,u),E(a,c,s(i),add(1,mul(1,u)))))
const atOne=i=>imp(le(i,l),E(a,c,i,i))
const baseOne=intro('hyp')
const pOne=invoke([j,u],[lt(j,l),E(a,c,j,u)],E(a,c,s(j),add(1,mul(1,u))),[i,i],['hyp',mp(le(i,l),'hyp',weaken(i,l))])
const advOne=intro(change(t=>E(a,c,s(i),t),add(1,mul(1,i)),s(i),'ring',pOne))
const outOne=have(all(i,atOne(i)),induct(i,baseOne,advOne),sameEntry(a,c,l,end1,l,'hyp',mp(le(l,l),spec(j,atOne(j),l),refl(l))))
lemma('digits_unary_trace',[a,c,l,end1],[E(a,c,0,0),E(a,c,l,end1),stepOne],eq(end1,l),outOne)
lemma('digits_zero_base',[x],[],eq(add(x,mul(0,0)),x),'ring')
bundled('scope_digits_inverse',['digits_reverse_quotient_trace','digits_unary_trace','digits_zero_base'])

const [aa,cc,dd,ee,ll,bb,ii,jj,xx,yy,hh,kk,zz,ti,tj,tx,ty]=vars('stateCode stateStride digitCode digitStride length radix index query current queryDigit prev input out instIndex instQuery instState instDigit')
const HE=(x,y)=>add(y,mul(bb,x))
const st=every([ii,xx,yy],impl(lt(ii,ll),E(aa,cc,ii,xx),E(dd,ee,ii,yy),E(aa,cc,s(ii),HE(xx,yy))))
const member=(i,x)=>{const [j,y]=vars("memberIndex memberValue");return every([j,y],impl(lt(j,i),E(dd,ee,j,y),le(y,x)))}
const P=i=>{const x=v("stateValue");return imp(le(i,ll),all(x,imp(E(aa,cc,i,x),member(i,x))))}
const b0=intro(gens([xx],intro(gens([jj,yy],intros(2,absurd(conflict(jj,0,'hyp',zero(jj))))))))
const fstep=invoke([ti,tx,ty],[lt(ti,ll),E(aa,cc,ti,tx),E(dd,ee,ti,ty)],E(aa,cc,s(ti),HE(tx,ty)),[ii,hh,kk])
const endE=sameEntry(aa,cc,s(ii),HE(hh,kk),xx,fstep,'hyp')
const hLe=weaken(0,bb,'hyp')
const fromPrev=convert(hh,HE(hh,kk),mul(1,hh),HE(hh,kk),trans(mul(1,hh),mul(bb,hh),HE(hh,kk),
  times(1,bb,hh,hh,'hyp',refl(hh)),witness(kk,'ring')))
const fromDigit=witness(mul(bb,hh),'rfl')
const old=mp(le(ii,ll),'hyp',weaken(ii,ll))
const inv=invoke([tx],[E(aa,cc,ii,tx)],member(ii,tx),[hh],['hyp'],old)
const prevBound=invoke([tj,ty],[lt(tj,ii),E(dd,ee,tj,ty)],le(ty,hh),[jj,yy],[strict(jj,ii,unsucc(jj,ii,'hyp'),'hyp'),'hyp'],inv)
const eqQuery=change(t=>E(dd,ee,t,yy),jj,ii,'hyp','hyp')
const digitEq=sameEntry(dd,ee,ii,yy,kk,eqQuery,'hyp')
const one=change(t=>le(t,xx),kk,yy,sym(digitEq),change(t=>le(kk,t),HE(hh,kk),xx,endE,fromDigit))
const two=change(t=>le(yy,t),HE(hh,kk),xx,endE,trans(yy,hh,HE(hh,kk),prevBound,fromPrev))
const adv=intro(gens([xx],intro(gens([jj,yy],intros(2,obtain(hh,E(aa,cc,ii,hh),readEntry(aa,cc,ii),obtain(kk,E(dd,ee,ii,kk),readEntry(dd,ee,ii),cases(le(yy,xx),eq(jj,ii),one,two))))))))
const resProof=have(all(ii,P(ii)),induct(ii,b0,adv),invoke([tx],[E(aa,cc,ll,tx)],member(ll,tx),[zz],['hyp'],mp(le(ll,ll),spec(ti,P(ti),ll),refl(ll))))
lemma('digits_member_horner_bound',[aa,cc,dd,ee,ll,bb,zz],[lt(0,bb),E(aa,cc,0,0),E(aa,cc,ll,zz),st],member(ll,zz),resProof)
bundled('scope_digits_zero_members',['digits_member_horner_bound'])
bundled('scope_digits_of_horner',['digits_member_horner_bound','scope_digits_add'])
const ids=['scope_digits_add','scope_digits_small','scope_digits_inverse','scope_digits_zero_members','scope_digits_of_horner']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
