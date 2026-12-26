import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,imp,impl,conj,and,all,every,ex,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,gen,gens,witness,left,right,have,induct,spec,unpack} from '../tools/calculus.mjs'
import {refl,weaken,change,trans,unsucc,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {remainder as R,sub as S,power as P,division as D,modEq as ME} from '../tools/graphs.mjs'
import {monoPow,powerValue} from '../tools/power.mjs'
import {subEq} from '../tools/truncated.mjs'
import {remBound,residuesEqual,sameRemainder,readR} from '../tools/mod-order.mjs'
import {remWitness} from '../tools/division.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,c,d,N,q,sft,v,u,w,i,x,y,p,t,ii,xx,yy,rr,tt]=vars('firstCode firstStride secondCode secondStride length modulus offset start endA endB index value secondValue prevA prevB instIndex instValue instSecond instResult instMod')
const F=x=>add(mul(x,x),sft)
const step=(a,b)=>every([ii,xx],impl(lt(ii,N),E(a,b,ii,xx),ex(rr,and(R(F(xx),q,rr),E(a,b,s(ii),rr)))))
const inv=i=>impl(le(i,N),every([xx,yy],impl(E(a,b,i,xx),E(c,d,i,yy),eq(xx,yy))))
const base=intro(gens([x,y],intros(2,via(v,sameEntry(a,b,0,x,v),sameEntry(c,d,0,v,y)))))
const prev=invoke([xx,yy],[E(a,b,i,xx),E(c,d,i,yy)],eq(xx,yy),[p,t],[],mp(le(i,N),'hyp',weaken(i,N)))
const pA=invoke([ii,xx],[lt(ii,N),E(a,b,ii,xx)],ex(rr,and(R(F(xx),q,rr),E(a,b,s(ii),rr))),[i,p])
const pB=invoke([ii,xx],[lt(ii,N),E(c,d,ii,xx)],ex(rr,and(R(F(xx),q,rr),E(c,d,s(ii),rr))),[i,t])
const [ra,rb]=vars('nextA nextB')
const rEq=apply('remainder_unique',[F(t),q,ra,rb],[change(z=>R(F(z),q,ra),p,t,prev,'hyp'),'hyp'])
const eqNext=via(ra,sameEntry(a,b,s(i),x,ra),rb,rEq,sameEntry(c,d,s(i),rb,y))
const advance=intro(gens([x,y],intros(2,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(t,E(c,d,i,t),readEntry(c,d,i),obtain(ra,and(R(F(p),q,ra),E(a,b,s(i),ra)),pA,unpack([R(F(p),q,ra),E(a,b,s(i),ra)],'hyp',obtain(rb,and(R(F(t),q,rb),E(c,d,s(i),rb)),pB,unpack([R(F(t),q,rb),E(c,d,s(i),rb)],'hyp',eqNext)))))))))
const final=invoke([xx,yy],[E(a,b,N,xx),E(c,d,N,yy)],eq(xx,yy),[u,w],['hyp','hyp'],mp(le(N,N),spec(ii,inv(ii),N,induct(i,base,advance)),refl(N)))
lemma('scope_ll_trace_unique',[a,b,c,d,N,q,sft,v,u,w],[E(a,b,0,v),E(c,d,0,v),step(a,b),step(c,d),E(a,b,N,u),E(c,d,N,w)],eq(u,w),final)
const [exponent,modulus,nx,re,cut,delta,rr2,kk]=vars('exponent modulus input residue subtractResult shiftedOffset nextRemainder quotient')
const powStrict=apply('power_strict_exponent',[2,0,exponent,1,s(modulus)],[refl(2),'hyp',use('power_start',2),'hyp'])
lemma('scope_ll_modulus_pos',[exponent,modulus],[P(2,exponent,s(modulus)),lt(0,exponent)],lt(0,modulus),unsucc(1,modulus,powStrict))
const pw2=powerValue(2,2,mul(2,2),4,'ring',apply('power_at_two',[2]))
const powMono=monoPow(2,2,exponent,4,s(modulus),posSucc(1),'hyp',pw2,'hyp')
lemma('scope_ll_modulus_ge2',[exponent,modulus],[P(2,exponent,s(modulus)),le(2,exponent)],le(2,modulus),trans(2,3,modulus,witness(1),unsucc(3,modulus,powMono)))
const bound=remBound(nx,modulus,re,'hyp')
lemma('scope_ll_rem_bound',[nx,modulus,re],[R(nx,modulus,re),lt(0,modulus)],lt(re,modulus),bound)
const negSum=subEq(modulus,s(re),cut,bound,'hyp')
lemma('scope_ll_neg_bound',[nx,modulus,re,cut],[R(nx,modulus,re),lt(0,modulus),S(modulus,s(re),cut)],lt(cut,modulus),witness(re,via(add(s(re),cut),'ring',negSum)))
const small=apply('division_remainder',[nx,modulus,0,nx],[both('hyp','ring')])
lemma('scope_ll_mod_small',[nx,modulus,re],[R(nx,modulus,re),lt(nx,modulus)],eq(re,nx),apply('remainder_unique',[nx,modulus,re,nx],['hyp',small]))
const qPos=trans(1,2,modulus,posSucc(1),'hyp')
const reSmall=remBound(cut,modulus,re,qPos)
const divWitness=remWitness(cut,modulus,re,qPos)
const s1=subEq(mul(nx,nx),2,cut,'hyp','hyp'),s2=subEq(modulus,2,delta,'hyp','hyp')
const shiftEq=via(add(modulus,add(mul(modulus,kk),re)),'ring',add(modulus,cut),rw(add(mul(modulus,kk),re),cut,'hyp'),add(add(2,delta),cut),rw(modulus,add(2,delta),sym(s2)),add(add(2,cut),delta),'ring',rw(add(2,cut),mul(nx,nx),s1))
const rShift=apply('division_remainder',[add(mul(nx,nx),delta),modulus,s(kk),re],[both(reSmall,shiftEq)])
const answer=obtain(kk,eq(add(mul(modulus,kk),re),cut),right(lt(re,modulus),divWitness),apply('remainder_unique',[add(mul(nx,nx),delta),modulus,re,rr2],[rShift,'hyp']))
lemma('scope_ll_mod_shift',[nx,modulus,cut,delta,re,rr2],[le(2,modulus),le(2,mul(nx,nx)),S(mul(nx,nx),2,cut),S(modulus,2,delta),R(cut,modulus,re),R(add(mul(nx,nx),delta),modulus,rr2)],eq(re,rr2),answer)
const [mx,mr,md,mu,mv,mq]=vars('modInput modInputResidue modOffset modEnd1 modEnd2 modModulus')
const congr=apply('nat_mod_mod_eq',[mx,mq,mr])
const addCong=apply('nat_mod_eq_add_right',[mq,mr,mx,md],[congr])
lemma('scope_ll_mod_add_reduce',[mx,mr,md,mq,mu,mv],[R(mx,mq,mr),R(add(mx,md),mq,mu),R(add(mr,md),mq,mv)],eq(mu,mv),sym(residuesEqual(mq,add(mr,md),add(mx,md),mv,mu,addCong,'hyp','hyp')))
const mulCong=apply('nat_mod_eq_mul',[mq,mr,mx,mr,mx],[congr,congr])
const squareCong=apply('nat_mod_eq_add_right',[mq,mul(mr,mr),mul(mx,mx),md],[mulCong])
lemma('scope_ll_mod_square_reduce',[mx,mr,md,mq,mu,mv],[R(mx,mq,mr),R(add(mul(mx,mx),md),mq,mu),R(add(mul(mr,mr),md),mq,mv)],eq(mu,mv),sym(residuesEqual(mq,add(mul(mr,mr),md),add(mul(mx,mx),md),mv,mu,squareCong,'hyp','hyp')))
const [initial,finalA,finalB]=vars('initialResidue plainEnd modularEnd')
const plainStep=every([ii,xx],impl(lt(ii,N),E(a,b,ii,xx),ex(rr,conj(S(mul(xx,xx),2,rr),le(2,mul(xx,xx)),E(a,b,s(ii),rr)))))
const rinv=i=>impl(le(i,N),every([xx,yy],impl(E(a,b,i,xx),E(c,d,i,yy),R(xx,q,yy))))
const rbase=intro(gens([x,y],intros(2,change(v=>R(x,q,v),initial,y,sym(sameEntry(c,d,0,y,initial)),change(v=>R(v,q,initial),4,x,sym(sameEntry(a,b,0,x,4)),'hyp')))))
const rIH=invoke([xx,yy],[E(a,b,i,xx),E(c,d,i,yy)],R(xx,q,yy),[p,t],[],mp(le(i,N),'hyp',weaken(i,N)))
const rA=invoke([ii,xx],[lt(ii,N),E(a,b,ii,xx)],ex(rr,conj(S(mul(xx,xx),2,rr),le(2,mul(xx,xx)),E(a,b,s(ii),rr))),[i,p])
const rB=invoke([ii,xx],[lt(ii,N),E(c,d,ii,xx)],ex(rr,and(R(F(xx),q,rr),E(c,d,s(ii),rr))),[i,t])
const [za,zb,zr,zs]=vars('nextPlain nextMod remainderPlain remainderShifted')
const rSquareEq=apply('scope_ll_mod_square_reduce',[p,t,sft,q,zs,zb],[rIH,'hyp','hyp'])
const rShiftEq=apply('scope_ll_mod_shift',[p,q,za,sft,zr,zs],['hyp','hyp','hyp','hyp','hyp','hyp'])
const residue=change(v=>R(za,q,v),zr,zb,via(zs,rShiftEq,rSquareEq),'hyp')
const rEnd=change(v=>R(v,q,y),za,x,sameEntry(a,b,s(i),za,x),change(v=>R(za,q,v),zb,y,sameEntry(c,d,s(i),zb,y),residue))
const rNext=intro(gens([x,y],intros(2,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(t,E(c,d,i,t),readEntry(c,d,i),obtain(za,conj(S(mul(p,p),2,za),le(2,mul(p,p)),E(a,b,s(i),za)),rA,unpack([S(mul(p,p),2,za),le(2,mul(p,p)),E(a,b,s(i),za)],'hyp',obtain(zb,and(R(F(t),q,zb),E(c,d,s(i),zb)),rB,unpack([R(F(t),q,zb),E(c,d,s(i),zb)],'hyp',readR(za,q,zr,readR(F(p),q,zs,rEnd)))))))))))
const rFinal=invoke([xx,yy],[E(a,b,N,xx),E(c,d,N,yy)],R(xx,q,yy),[finalA,finalB],['hyp','hyp'],mp(le(N,N),spec(ii,rinv(ii),N,induct(i,rbase,rNext)),refl(N)))
lemma('scope_ll_plain_mod_trace',[a,b,c,d,N,q,sft,initial,finalA,finalB],[le(2,q),S(q,2,sft),R(4,q,initial),E(a,b,0,4),E(c,d,0,initial),plainStep,step(c,d),E(a,b,N,finalA),E(c,d,N,finalB)],R(finalA,q,finalB),rFinal)
lemma('scope_ll_modulus_ge3',[exponent,modulus],[P(2,exponent,s(modulus)),le(2,exponent)],le(3,modulus),unsucc(3,modulus,powMono))
const ids=['beta_append','scope_ll_trace_unique','scope_ll_modulus_pos','scope_ll_modulus_ge2','scope_ll_rem_bound','scope_ll_neg_bound','scope_ll_mod_small','scope_ll_mod_shift','scope_ll_mod_add_reduce','scope_ll_mod_square_reduce','scope_ll_plain_mod_trace','scope_ll_modulus_ge3','remainder_unique']
const Fm=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_lucas_lehmer_zmod';lemma(id,[],[],conj(...ids.map(Fm)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
