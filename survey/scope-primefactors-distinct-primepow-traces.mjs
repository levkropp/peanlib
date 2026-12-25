import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,replace,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,plusLt,ltLe,posSucc,timesLt,strict,unsucc,conflict,trans,eqLE,succLe,posPred,notLt,notLe,ne} from '../tools/order.mjs'
import {entry as E,divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {nonzero} from '../tools/prime.mjs'
import {factorLeft,dividesMul} from '../tools/scaling.mjs'
import {dvdLE,reverse,forward,pos} from '../tools/divisibility.mjs'
import {dividesThrough,selfDvd} from '../tools/euclid.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {quotient as Q,remainder as R} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const append=entries.get('beta_append'),appendFormula=every(append.xs,impl(...append.hs,append.goal))
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function bundled(id,claims){function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}return lemma(id,[],[],conj(appendFormula,...claims.map(formula)),pack([use('beta_append'),...claims.map(k=>use(k))]))}
const [a,c,d,e,l,i,j,u,vv,h,k,end1,end2,dig,next,uu,ww]=vars('code1 stride1 code2 stride2 length index j current1 current2 prev1 prev2 end1 end2 digit next inst1 inst2')
const step=every([i,u,vv],impl(lt(i,l),E(a,c,i,u),E(d,e,i,vv),exists([dig,next],conj(Q(next,dig,vv),dvd(dig,next),E(a,c,s(i),mul(dig,u)),E(d,e,s(i),next)))))
const at=i=>imp(le(i,l),every([u,vv],impl(E(a,c,i,u),E(d,e,i,vv),eq(u,vv))))
const base=intro(gens([u,vv],intros(2,via(1,sameEntry(a,c,0,u,1),sym(sameEntry(d,e,0,vv,1))))))
const ih=invoke([uu,ww],[E(a,c,i,uu),E(d,e,i,ww)],eq(uu,ww),[h,k],[],mp(le(i,l),'hyp',weaken(i,l)))
const nextF=mul(dig,h)
const parts=[Q(next,dig,k),dvd(dig,next),E(a,c,s(i),nextF),E(d,e,s(i),next)]
const sel=invoke([j,uu,ww],[lt(j,l),E(a,c,j,uu),E(d,e,j,ww)],exists([dig,next],conj(Q(next,dig,ww),dvd(dig,next),E(a,c,s(j),mul(dig,uu)),E(d,e,s(j),next))),[i,h,k])
const nextEq=via(nextF,sameEntry(a,c,s(i),u,nextF),mul(dig,k),rw(h,k,ih),next,apply('mul_quotient_of_dvd',[dig,next,k]),sameEntry(d,e,s(i),next,vv))
const advance=intro(gens([u,vv],intros(2,obtain(h,E(a,c,i,h),readEntry(a,c,i),obtain(k,E(d,e,i,k),readEntry(d,e,i),obtainAll([dig,next],conj(...parts),sel,unpack(parts,'hyp',nextEq)))))))
const claim=have(all(i,at(i)),induct(i,base,advance),invoke([u,vv],[E(a,c,l,u),E(d,e,l,vv)],eq(u,vv),[end1,end2],[],mp(le(l,l),spec(j,at(j),l),refl(l))))
lemma('factor_reverse_quotient_trace',[a,c,d,e,l,end1,end2],[E(a,c,0,1),E(d,e,0,1),E(a,c,l,end1),E(d,e,l,end2),step],eq(end1,end2),claim)

bundled('scope_primefactors_product',['factor_reverse_quotient_trace'])
const [aa,cc,dd,ee,ll,bb,ii,jj,xx,yy,hh,kk,zz,ti,tj,tx,ty]=vars('stateCode stateStride digitCode digitStride length radix index query current queryDigit prev input out instIndex instQuery instState instDigit')
const HE=(x,y)=>mul(y,x)
const st=every([ii,xx,yy],impl(lt(ii,ll),E(aa,cc,ii,xx),E(dd,ee,ii,yy),E(aa,cc,s(ii),HE(xx,yy))))
const member=(i,x)=>{const [j,y]=vars("memberIndex memberValue");return every([j,y],impl(lt(j,i),E(dd,ee,j,y),dvd(y,x)))}
const P=i=>{const x=v("stateValue");return imp(le(i,ll),all(x,imp(E(aa,cc,i,x),member(i,x))))}
const b0=intro(gens([xx],intro(gens([jj,yy],intros(2,absurd(conflict(jj,0,'hyp',zero(jj))))))))
const fstep=invoke([ti,tx,ty],[lt(ti,ll),E(aa,cc,ti,tx),E(dd,ee,ti,ty)],E(aa,cc,s(ti),HE(tx,ty)),[ii,hh,kk])
const endE=sameEntry(aa,cc,s(ii),HE(hh,kk),xx,fstep,'hyp')
const fromDigit=factorLeft(kk,hh)
const old=mp(le(ii,ll),'hyp',weaken(ii,ll))
const inv=invoke([tx],[E(aa,cc,ii,tx)],member(ii,tx),[hh],['hyp'],old)
const prevBound=invoke([tj,ty],[lt(tj,ii),E(dd,ee,tj,ty)],dvd(ty,hh),[jj,yy],[strict(jj,ii,unsucc(jj,ii,'hyp'),'hyp'),'hyp'],inv)
const eqQuery=change(t=>E(dd,ee,t,yy),jj,ii,'hyp','hyp')
const digitEq=sameEntry(dd,ee,ii,yy,kk,eqQuery,'hyp')
const one=change(t=>dvd(t,xx),kk,yy,sym(digitEq),change(t=>dvd(kk,t),HE(hh,kk),xx,endE,fromDigit))
const two=change(t=>dvd(yy,t),HE(hh,kk),xx,endE,dividesMul(yy,kk,hh,prevBound))
const adv=intro(gens([xx],intro(gens([jj,yy],intros(2,obtain(hh,E(aa,cc,ii,hh),readEntry(aa,cc,ii),obtain(kk,E(dd,ee,ii,kk),readEntry(dd,ee,ii),cases(dvd(yy,xx),eq(jj,ii),one,two))))))))
const resProof=have(all(ii,P(ii)),induct(ii,b0,adv),invoke([tx],[E(aa,cc,ll,tx)],member(ll,tx),[zz],['hyp'],mp(le(ll,ll),spec(ti,P(ti),ll),refl(ll))))
lemma('factor_product_member_divides',[aa,cc,dd,ee,ll,zz],[E(aa,cc,0,1),E(aa,cc,ll,zz),st],member(ll,zz),resProof)

const [nn,pp]=vars('number member')
lemma('factor_member_le',[pp,nn],[dvd(pp,nn),neg(eq(nn,0))],le(pp,nn),dvdLE(pp,nn))
bundled('scope_primefactors_member_dvd',['factor_reverse_quotient_trace','factor_product_member_divides'])
bundled('scope_primefactors_member_le',['factor_reverse_quotient_trace','factor_product_member_divides','factor_member_le'])
{
const [n,k,m,d,t,j,h]=vars('number candidate least divisor half instDiv prev')
const noSmall=(n,k)=>{const d=v('small');return every([d],impl(lt(1,d),lt(d,k),neg(dvd(d,n))))}
const least=(n,m)=>conj(lt(1,m),dvd(m,n),noSmall(n,m))
const smallBase=gen(d,intros(2,change(x=>neg(dvd(x,n)),2,d,sym(eqLE(d,2,unsucc(d,2,'hyp'),'hyp')),'hyp')))
lemma('minfac_nosmall_three',[n],[neg(dvd(2,n))],noSmall(n,3),smallBase)
lemma('minfac_even_least',[n],[dvd(2,n)],least(n,2),both(refl(2),both('hyp',gen(d,intros(2,absurd(conflict(d,2)))))))
const oddK=add(mul(2,t),1)
const K2=s(s(oddK))
const early=invoke([j],[lt(1,j),lt(j,oddK)],neg(dvd(j,n)),[d])
const equalCase=change(x=>neg(dvd(x,n)),oddK,d,sym(),'hyp')
const nextEqual=eqLE(d,s(oddK),unsucc(d,s(oddK),'hyp'),strict(oddK,d,notLt(d,oddK),intro(mp(eq(d,oddK),'hyp',sym()))))
const evenNext=witness(s(t),via(s(oddK),'ring',sym(nextEqual)))
const impossible=intro(mp(dvd(2,n),'hyp',dividesThrough(2,d,n,evenNext,'hyp')))
const extend=gen(d,intros(2,cases(neg(dvd(d,n)),lt(d,oddK),early,cases(neg(dvd(d,n)),eq(d,oddK),equalCase,impossible))))
lemma('minfac_nosmall_advance',[n,t],[noSmall(n,oddK),neg(dvd(oddK,n)),neg(dvd(2,n))],noSmall(n,K2),extend)
const below=gen(d,intros(2,invoke([j],[lt(1,j),lt(j,k)],neg(dvd(j,n)),[d],['hyp',change(x=>lt(d,x),s(h),k,sym(),succLe(d,h))])))
const sqBound=change(x=>lt(n,mul(x,x)),k,s(h),'hyp','hyp')
const primeStop=obtain(h,eq(k,s(h)),posPred(k,weaken(1,k)),apply('prime_of_no_small_divisor',[n,h],['hyp',sqBound,below]))
lemma('minfac_terminal_prime',[n,k],[lt(1,n),lt(1,k),lt(n,mul(k,k)),noSmall(n,k)],Pr(n),primeStop)
const primeNosmall=gen(d,intros(3,mp(Pr(n),apply('nat_not_prime_of_dvd_of_lt',[d,n]),apply('minfac_terminal_prime',[n,k]))))
lemma('minfac_terminal_least',[n,k],[lt(1,n),lt(1,k),lt(n,mul(k,k)),noSmall(n,k)],least(n,n),both('hyp',both(selfDvd(n),primeNosmall)))
const leastPrimeProof=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',
  reverse(Pr(m),and(lt(1,m),noSmall(m,m)),use('nat_prime_def_lt_prime',m),
    both('hyp',gen(d,intros(3,invoke([j],[lt(1,j),lt(j,m),dvd(j,n)],'bot',[d],['hyp','hyp',dividesThrough(d,m,n)]))))))
lemma('minfac_least_prime',[n,m],[least(n,m)],Pr(m),leastPrimeProof)

}

const [sa,sb,da,db,len,pval,idx,xval,dval,jidx,prev,digit,instI,instX,instD,endValue]=vars('productCode stride factorCode factorStride len prime index value dvalue witnessIndex prev digit instIndex instProduct instDigit endValue')
const productStep=every([instI,instX,instD],impl(lt(instI,len),E(sa,sb,instI,instX),E(da,db,instI,instD),E(sa,sb,s(instI),mul(instD,instX))))
const primeRows=every([instI,instD],impl(lt(instI,len),E(da,db,instI,instD),Pr(instD)))
const occurs=k=>{const j=v('occurrence');return ex(j,and(lt(j,k),E(da,db,j,pval)))}
const Pred=k=>{const x=v('state');return imp(le(k,len),all(x,impl(E(sa,sb,k,x),dvd(pval,x),occurs(k))))}
const base0=intro(gens([xval],intros(2,absurd(mp(dvd(pval,1),apply('nat_prime_not_dvd_one',[pval]),change(t=>dvd(pval,t),xval,1,sameEntry(sa,sb,0,xval,1),'hyp'))))))
const succCell=invoke([instI,instX,instD],[lt(instI,len),E(sa,sb,instI,instX),E(da,db,instI,instD)],E(sa,sb,s(instI),mul(instD,instX)),[idx,prev,digit])
const endEq=sameEntry(sa,sb,s(idx),mul(digit,prev),xval,succCell,'hyp')
const dvdMul=change(t=>dvd(pval,t),xval,mul(digit,prev),sym(endEq),'hyp')
const digitPrime=invoke([instI,instD],[lt(instI,len),E(da,db,instI,instD)],Pr(instD),[idx,digit])
const eqDigit=forward(dvd(pval,digit),eq(pval,digit),apply('nat_prime_dvd_prime_iff_eq',[pval,digit],['hyp',digitPrime]))
const hit=witness(idx,both(refl(s(idx)),change(t=>E(da,db,idx,t),digit,pval,sym(eqDigit),'hyp')))
const prevDvd=mp(neg(dvd(pval,digit)),forward(dvd(pval,mul(digit,prev)),imp(neg(dvd(pval,digit)),dvd(pval,prev)),apply('nat_prime_dvd_mul',[pval,digit,prev]),dvdMul),'hyp')
const oldPrime=invoke([instX],[E(sa,sb,idx,instX),dvd(pval,instX)],occurs(idx),[prev],['hyp',prevDvd],mp(le(idx,len),'hyp',weaken(idx,len)))
const keep=obtain(jidx,and(lt(jidx,idx),E(da,db,jidx,pval)),oldPrime,unpack([lt(jidx,idx),E(da,db,jidx,pval)],'hyp',witness(jidx,both(ltLe(jidx,idx,s(idx),'hyp',use('le_succ',idx)),'hyp'))))
const advancePrime=intro(gens([xval],intros(2,obtain(prev,E(sa,sb,idx,prev),readEntry(sa,sb,idx),obtain(digit,E(da,db,idx,digit),readEntry(da,db,idx),cases(occurs(s(idx)),dvd(pval,digit),hit,keep))))))
const memberProof=have(all(idx,Pred(idx)),induct(idx,base0,advancePrime),invoke([instX],[E(sa,sb,len,instX),dvd(pval,instX)],occurs(len),[endValue],[],mp(le(len,len),spec(instI,Pred(instI),len),refl(len))))
lemma('factor_prime_divisor_occurs',[sa,sb,da,db,len,pval,endValue],[Pr(pval),E(sa,sb,0,1),E(sa,sb,len,endValue),dvd(pval,endValue),productStep,primeRows],occurs(len),memberProof)
bundled('scope_primefactors_prime_dvd_iff',['factor_reverse_quotient_trace','factor_product_member_divides','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime','factor_prime_divisor_occurs'])

const [cp,cx,cy]=vars('positiveFactor leftProduct rightProduct')
lemma('factor_product_cancel',[cp,cx,cy],[lt(0,cp),eq(mul(cp,cx),mul(cp,cy))],eq(cx,cy),mulCancel(cx,cy,cp,via(mul(cp,cx),'ring',mul(cp,cy),'hyp','ring'),nonzero(cp)))
bundled('scope_primefactors_unique',['factor_reverse_quotient_trace','factor_product_member_divides','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime','factor_prime_divisor_occurs','factor_product_cancel','nat_prime_two'])
{
const [n,m,q]=vars('cardNumber cardFactor cardQuotient')
lemma('factor_rec_base_zero',[],[lt(1,0)],'bot',conflict(1,0,'hyp',zero(1)))
lemma('factor_rec_base_one',[],[lt(1,1)],'bot',mp(lt(1,1),use('lt_irrefl',1),'hyp'))
const lower=apply('quotient_lower',[n,m,q])
const pos=ltLe(0,1,n,refl(1),weaken(1,n,'hyp'))
const greater=convert(s(n),mul(m,q),s(mul(1,n)),mul(m,q),timesLt(1,m,n,q,'hyp',pos,'hyp'))
lemma('factor_rec_quotient_lt',[n,m,q],[lt(1,n),lt(1,m),Q(n,m,q)],lt(q,n),notLe(n,q,intro(conflict(n,mul(m,q),greater,lower))))

const k=v('cardLength'); lemma('factor_card_reflexive',[k],[],eq(k,k),'rfl');
}
bundled('scope_primefactors_cardinality',['factor_reverse_quotient_trace','factor_product_member_divides','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime','factor_prime_divisor_occurs','factor_product_cancel','factor_rec_base_zero','factor_rec_base_one','factor_rec_quotient_lt','factor_card_reflexive'])
{
const [n,m,j]=vars('sortedNumber sortedLeast sortedInst'); const noSmall=(n,k)=>{const d=v('small');return every([d],impl(lt(1,d),lt(d,k),neg(dvd(d,n))))}; const least=(n,m)=>conj(lt(1,m),dvd(m,n),noSmall(n,m));
const [qstate,pfac]=vars('nextState nextFactor')
const orderLeast=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',notLt(pfac,m,intro(invoke([j],[lt(1,j),lt(j,m),dvd(j,n)],'bot',[pfac]))))
lemma('minfac_least_order',[n,m,pfac],[least(n,m),lt(1,pfac),dvd(pfac,n)],le(m,pfac),orderLeast)
const quotProduct=apply('mul_quotient_of_dvd',[m,n,qstate])
const qDvd=witness(m,via(mul(m,qstate),'ring',quotProduct))
const pDvd=dividesThrough(pfac,qstate,n,'hyp',qDvd)
const nextOrder=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',unpack([lt(1,pfac),dvd(pfac,qstate),noSmall(qstate,pfac)],'hyp',apply('minfac_least_order',[n,m,pfac],['hyp','hyp',pDvd])))
lemma('minfac_next_order',[n,qstate,m,pfac],[least(n,m),least(qstate,pfac),Q(n,m,qstate)],le(m,pfac),nextOrder)
const [aa,bb,len,ind,ii,xx,yy,zz,ti,tx,ty,outI,outJ,outX,outY]=vars('code stride len later index valLeft valRight valPrev instIndex instLeft instRight outI outJ outLeft outRight')
const adjacency=every([ti,tx,ty],impl(lt(s(ti),len),E(aa,bb,ti,tx),E(aa,bb,s(ti),ty),le(tx,ty)))
const row=j=>{const [i,x,y]=vars('earlier left right');return every([i,x,y],impl(lt(i,j),E(aa,bb,i,x),E(aa,bb,j,y),le(x,y)))}
const S=j=>imp(lt(j,len),row(j))
const base=intro(gens([ii,xx,yy],intros(3,absurd(conflict(ii,0,'hyp',zero(ii))))))
const nextLe=invoke([ti,tx,ty],[lt(s(ti),len),E(aa,bb,ti,tx),E(aa,bb,s(ti),ty)],le(tx,ty),[ind,zz,yy])
const eqLeft=change(t=>E(aa,bb,t,xx),ii,ind,'hyp','hyp')
const sameLeft=sameEntry(aa,bb,ind,xx,zz,eqLeft,'hyp')
const equal=change(t=>le(t,yy),zz,xx,sym(sameLeft),nextLe)
const oldI=invoke([ti,tx,ty],[lt(ti,ind),E(aa,bb,ti,tx),E(aa,bb,ind,ty)],le(tx,ty),[ii,xx,zz],[strict(ii,ind,unsucc(ii,ind,'hyp'),'hyp'),'hyp','hyp'],mp(lt(ind,len),'hyp',ltLe(ind,s(ind),len,refl(s(ind)),weaken(s(ind),len,'hyp'))))
const earlier=trans(xx,zz,yy,oldI,nextLe)
const advance=intro(gens([ii,xx,yy],intros(3,obtain(zz,E(aa,bb,ind,zz),readEntry(aa,bb,ind),cases(le(xx,yy),eq(ii,ind),equal,earlier)))))
const res=have(all(ind,S(ind)),induct(ind,base,advance),invoke([ti,tx,ty],[lt(ti,outJ),E(aa,bb,ti,tx),E(aa,bb,outJ,ty)],le(tx,ty),[outI,outX,outY],[],mp(lt(outJ,len),spec(ti,S(ti),outJ),'hyp')))
lemma('factor_sorted_trace',[aa,bb,len,outI,outJ,outX,outY],[lt(outI,outJ),lt(outJ,len),E(aa,bb,outI,outX),E(aa,bb,outJ,outY),adjacency],le(outX,outY),res)

}
bundled('scope_primefactors_distinct_card',['factor_reverse_quotient_trace','factor_product_member_divides','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime','factor_prime_divisor_occurs','factor_product_cancel','factor_rec_base_zero','factor_rec_base_one','factor_rec_quotient_lt','factor_card_reflexive','minfac_next_order','factor_sorted_trace','nat_eq_one_of_dvd_coprimes'])
bundled('scope_primefactors_distinct_primepow',['factor_reverse_quotient_trace','factor_product_member_divides','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime','factor_prime_divisor_occurs','factor_product_cancel','factor_rec_base_zero','factor_rec_base_one','factor_rec_quotient_lt','factor_card_reflexive','minfac_next_order','factor_sorted_trace','nat_eq_one_of_dvd_coprimes','nat_prime_dvd_mul'])
const ids=['scope_primefactors_product','scope_primefactors_member_dvd','scope_primefactors_member_le','scope_primefactors_prime_dvd_iff','scope_primefactors_unique','scope_primefactors_cardinality','scope_primefactors_distinct_card','scope_primefactors_distinct_primepow']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
