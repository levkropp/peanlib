import './rough-full-pa-graph.mjs'
import './half-smooth-arith-helper.mjs'
import './half-reciprocal-arith-helper.mjs'
import {entries,v,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,request,use,apply,have,invoke,induct,spec,cases,absurd,congr} from '../../tools/calculus.mjs'
import {entry as E,divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {power as Pow,sqrt as Root} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {zeroPower,nextPower} from '../../tools/power.mjs'
import {refl,zero,fromEq,trans,plus,times,change,weaken,strict,ne,conflict,posSucc,ltLe,leLt,succLe,unsucc,notLt} from '../../tools/order.mjs'
import {iff,forward,reverse,dvdLE} from '../../tools/divisibility.mjs'
import {dividesThrough} from '../../tools/euclid.mjs';import {nonzero} from '../../tools/prime.mjs'
import {injective,mapsInto} from '../../tools/finite.mjs'
import {countGraph,floorGraph,floorExists,floorSeries,weightGraph} from './rough-full-pa-graph.mjs'
const part=(fs,i,h='hyp')=>fs.length===1?h:i===0?left(conj(...fs.slice(1)),h):part(fs.slice(1),i-1,right(fs[0],h))
const sel=(k,p)=>and(le(k,p),Pr(p))
const bad=(k,n)=>{const p=v('halfRoughPrime');return ex(p,and(sel(k,p),dvd(p,n)))}
const smooth=(k,n)=>{const p=v('halfSmoothPrime');return and(neg(eq(n,0)),every([p],impl(Pr(p),dvd(p,n),lt(p,k))))}
const sf=d=>{const q=v('halfSquareFree');return all(q,imp(dvd(mul(q,q),d),eq(q,1)))}
const primeRange=(k,c,a,b)=>{const [i,p]=vars('primeIndex primeValue');return every([i,p],impl(lt(i,c),E(a,b,i,p),and(Pr(p),lt(p,k))))}
const primeCover=(k,c,a,b)=>{const [i,p]=vars('primeIndex primeValue');return all(p,impl(Pr(p),lt(p,k),ex(i,and(lt(i,c),E(a,b,i,p)))))}
const primeEnumParts=(k,c,a,b)=>[primeRange(k,c,a,b),primeCover(k,c,a,b),injective(a,b,c)]
const primeEnum=(...args)=>conj(...primeEnumParts(...args))
const maskLocal=(d,p,bit,x,y)=>conj(lt(bit,2),iff(eq(bit,1),dvd(p,d)),eq(y,add(mul(x,2),bit)))
const maskSteps=(pa,pb,c,d,ma,mb,ba,bb)=>{const [i,p,b,x,y]=vars('maskIndex maskPrime maskBit maskOld maskNext');return every([i,p,b,x,y],impl(lt(i,c),E(pa,pb,i,p),E(ba,bb,i,b),E(ma,mb,i,x),E(ma,mb,s(i),y),maskLocal(d,p,b,x,y)))}
const maskParts=(pa,pb,c,d,ma,mb,ba,bb,M)=>[E(ma,mb,0,0),E(ma,mb,c,M),maskSteps(pa,pb,c,d,ma,mb,ba,bb)]
const maskGraph=(...args)=>conj(...maskParts(...args))
const maskAt=(pa,pb,c,d,ma,mb,ba,bb,i,p,b,x,y,h='hyp')=>{const [j,q,z,u,v]=vars('maskStepIndex maskStepPrime maskStepBit maskPrev maskNext');return invoke([j,q,z,u,v],[lt(j,c),E(pa,pb,j,q),E(ba,bb,j,z),E(ma,mb,j,u),E(ma,mb,s(j),v)],maskLocal(d,q,z,u,v),[i,p,b,x,y],['hyp','hyp','hyp','hyp','hyp'],h)}
const maskCover=(pa,pb,j,d,e)=>{const [i,p]=vars('maskCoverIndex maskCoverPrime');return every([i,p],impl(lt(i,j),E(pa,pb,i,p),dvd(p,d),dvd(p,e)))}
// Every mask row is strictly below the corresponding binary power. Only graph
// bits and the exact power graph occur in the assumptions.
{
 const [pa,pb,c,d,ma,mb,ba,bb,M,T,i,x,y,z,p,b,w]=vars('mbPA mbPB mbCount mbNum mbMA mbMB mbBA mbBB mbMask mbPower mbI mbX mbY mbZ mbP mbBit mbOldPower')
 const mp=maskParts(pa,pb,c,d,ma,mb,ba,bb,M)
 const at=i=>{const [u,v]=vars('maskReadValue maskPowerValue');return every([u,v],impl(le(i,c),E(ma,mb,i,u),Pow(2,i,v),lt(u,v)))}
 const base=gens([x,z],intros(3,change(t=>lt(t,z),0,x,sym(sameEntry(ma,mb,0,x,0)),
   change(t=>lt(0,t),1,z,sym(zeroPower(2,z)),posSucc(0)))))
 const [u,v]=vars('maskOldRead maskOldPow')
 const ih=invoke([u,v],[le(i,c),E(ma,mb,i,u),Pow(2,i,v)],lt(u,v),[x,w],[weaken(i,c,'hyp'),'hyp','hyp'])
 const local=maskAt(pa,pb,c,d,ma,mb,ba,bb,i,p,b,x,y)
 const nextEq=nextPower(2,i,w,z,'hyp','hyp')
 const bound=apply('smooth_rank_bound',[x,b,w,2],[ih,'hyp'])
 const result=change(t=>lt(t,z),add(mul(x,2),b),y,sym(),
   change(t=>lt(add(mul(x,2),b),t),mul(w,2),z,sym(nextEq),bound))
 const step=gens([y,z],intros(3,obtain(x,E(ma,mb,i,x),readEntry(ma,mb,i),readPower(2,i,w,
   obtain(p,E(pa,pb,i,p),readEntry(pa,pb,i),obtain(b,E(ba,bb,i,b),readEntry(ba,bb,i),
     unpack([lt(b,2),iff(eq(b,1),dvd(p,d)),eq(y,add(mul(x,2),b))],local,result)))))))
 const final=invoke([u,v],[le(c,c),E(ma,mb,c,u),Pow(2,c,v)],lt(u,v),[M,T],[refl(c),'hyp','hyp'],spec(i,at(i),c,induct(i,base,step)))
 lemma('scope_half_mask_bound',[pa,pb,c,d,ma,mb,ba,bb,M,T],[maskGraph(pa,pb,c,d,ma,mb,ba,bb,M),Pow(2,c,T)],lt(M,T),unpack(mp,'hyp',final))
}
// Same complete masks imply every prime divisor at a represented prime index
// is shared. The proof walks backwards through equal radix digits by induction.
{
 const [pa,pb,c,d,e,a,b,ba,bb,A,f,g,fa,fb,B,i,x,y,X,Y,p,bit1,bit2,t,q]=vars('mePA mePB meC meD meE meA meB meBA meBB meEndA meF meG meFA meFB meEndB meI meX meY meNextX meNextY meP meBit1 meBit2 meT meQ')
 const m1=maskParts(pa,pb,c,d,a,b,ba,bb,A),m2=maskParts(pa,pb,c,e,f,g,fa,fb,B)
 const at=i=>{const [u,v]=vars('maskEqReadA maskEqReadB');return every([u,v],impl(le(i,c),E(a,b,i,u),E(f,g,i,v),eq(u,v),maskCover(pa,pb,i,d,e)))}
 const base=gens([x,y],intros(4,gens([t,q],intros(3,absurd(conflict(t,0,'hyp',zero(t)))))))
 const l1=maskAt(pa,pb,c,d,a,b,ba,bb,i,p,bit1,x,X),l2=maskAt(pa,pb,c,e,f,g,fa,fb,i,p,bit2,y,Y)
 const r1=[lt(bit1,2),iff(eq(bit1,1),dvd(p,d)),eq(X,add(mul(x,2),bit1))]
 const r2=[lt(bit2,2),iff(eq(bit2,1),dvd(p,e)),eq(Y,add(mul(y,2),bit2))]
 const radixEq=via(X,sym(),Y,'hyp','hyp')
 const parts=apply('smooth_rank_injective',[x,bit1,y,bit2,2],['hyp','hyp',radixEq])
 const oldEq=left(eq(bit1,bit2),parts),bitEq=right(eq(x,y),parts)
 const samePrime=change(z=>E(pa,pb,z,q),t,i,'hyp','hyp')
 const peq=sameEntry(pa,pb,i,q,p,samePrime,'hyp')
 const pd=change(z=>dvd(z,d),q,p,peq,'hyp')
 const bitOne=reverse(eq(bit1,1),dvd(p,d),'hyp',pd)
 const bitTwo=via(bit1,sym(bitEq),bitOne)
 const pe=forward(eq(bit2,1),dvd(p,e),'hyp',bitTwo)
 const current=change(z=>dvd(z,e),p,q,sym(peq),pe)
 const [u,v,j,w]=vars('meOldA meOldB meOldIndex meOldP')
 const prev=invoke([u,v],[le(i,c),E(a,b,i,u),E(f,g,i,v),eq(u,v)],maskCover(pa,pb,i,d,e),[x,y],
   [weaken(i,c,'hyp'),'hyp','hyp',oldEq])
 const earlier=invoke([j,w],[lt(j,i),E(pa,pb,j,w),dvd(w,d)],dvd(w,e),[t,q],[strict(t,i,unsucc(t,i),'hyp'),'hyp','hyp'],prev)
 const cover=gens([t,q],intros(3,cases(dvd(q,e),eq(t,i),current,earlier)))
 const step=gens([X,Y],intros(4,obtain(x,E(a,b,i,x),readEntry(a,b,i),
   obtain(y,E(f,g,i,y),readEntry(f,g,i),obtain(p,E(pa,pb,i,p),readEntry(pa,pb,i),
   obtain(bit1,E(ba,bb,i,bit1),readEntry(ba,bb,i),obtain(bit2,E(fa,fb,i,bit2),readEntry(fa,fb,i),
   unpack(r1,l1,unpack(r2,l2,cover)))))))))
 const final=invoke([u,v],[le(c,c),E(a,b,c,u),E(f,g,c,v),eq(u,v)],maskCover(pa,pb,c,d,e),[A,B],
   [refl(c),'hyp','hyp','hyp'],spec(i,at(i),c,induct(i,base,step)))
 lemma('scope_half_mask_cover',[pa,pb,c,d,e,a,b,ba,bb,A,f,g,fa,fb,B],
   [maskGraph(pa,pb,c,d,a,b,ba,bb,A),maskGraph(pa,pb,c,e,f,g,fa,fb,B),eq(A,B)],maskCover(pa,pb,c,d,e),unpack(m1,'hyp',unpack(m2,'hyp',final)))
}
export {smooth,primeEnum,maskGraph,maskCover,sf}

// Exact full smooth enumeration and prefix count graph. The enumeration
// completeness and no-dup conditions describe the represented finite input.
const smoothRange=(k,N,S,a,b)=>{const [i,n]=vars('smoothIndex smoothValue');return every([i,n],impl(lt(i,S),E(a,b,i,n),conj(lt(0,n),le(n,N),smooth(k,n))))}
const smoothCover=(k,N,S,a,b)=>{const [i,n]=vars('smoothIndex smoothValue');return all(n,impl(lt(0,n),le(n,N),smooth(k,n),ex(i,and(lt(i,S),E(a,b,i,n)))))}
const smoothEnumParts=(k,N,S,a,b)=>[smoothRange(k,N,S,a,b),smoothCover(k,N,S,a,b),injective(a,b,S)]
const smoothEnum=(...args)=>conj(...smoothEnumParts(...args))
const smoothCountStep=(k,i,x,y)=>and(imp(smooth(k,s(i)),eq(y,s(x))),imp(neg(smooth(k,s(i))),eq(y,x)))
const smoothCountSteps=(k,N,a,b)=>{const [i,x,y]=vars('smoothCountIndex smoothCountPrev smoothCountNext');return every([i,x,y],impl(lt(i,N),E(a,b,i,x),E(a,b,s(i),y),smoothCountStep(k,i,x,y)))}
const smoothCountParts=(k,N,a,b,S)=>[E(a,b,0,0),E(a,b,N,S),smoothCountSteps(k,N,a,b)]
const smoothCountGraph=(...args)=>conj(...smoothCountParts(...args))
const roughCountStep=(k,i,x,y)=>and(imp(bad(k,s(i)),eq(y,s(x))),imp(neg(bad(k,s(i))),eq(y,x)))
const roughCountSteps=(k,N,a,b)=>{const [i,x,y]=vars('roughCountIndex roughCountPrev roughCountNext');return every([i,x,y],impl(lt(i,N),E(a,b,i,x),E(a,b,s(i),y),roughCountStep(k,i,x,y)))}
const roughCountParts=(k,N,a,b,R)=>[E(a,b,0,0),E(a,b,N,R),roughCountSteps(k,N,a,b)]
const roughCountAt=(k,N,a,b,i,x,y,h='hyp')=>{const [j,u,v]=vars('rCountReadIndex rCountReadOld rCountReadNew');return invoke([j,u,v],[lt(j,N),E(a,b,j,u),E(a,b,s(j),v)],roughCountStep(k,j,u,v),[i,x,y],['hyp','hyp','hyp'],h)}
const smoothCountAt=(k,N,a,b,i,x,y,h='hyp')=>{const [j,u,v]=vars('sCountReadIndex sCountReadOld sCountReadNew');return invoke([j,u,v],[lt(j,N),E(a,b,j,u),E(a,b,s(j),v)],smoothCountStep(k,j,u,v),[i,x,y],['hyp','hyp','hyp'],h)}
const rankParts=(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,M)=>[
 lt(0,d),eq(mul(mul(s(r),s(r)),d),n),sf(d),maskGraph(pa,pb,c,d,ma,mb,ba,bb,M),eq(x,add(mul(M,root),r))]
const rankSpec=(...args)=>conj(...rankParts(...args))
const rankExists=(pa,pb,c,n,root,x)=>{const [d,r,ma,mb,ba,bb,M]=vars('rankSquarefree rankRootPred rankMaskA rankMaskB rankBitA rankBitB rankMask');return [d,r,ma,mb,ba,bb,M].reduceRight((g,z)=>ex(z,g),rankSpec(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,M))}
const rankGraph=(pa,pb,c,ea,eb,S,ra,rb,root)=>{const [i,n,x]=vars('rankIndex rankNumber rankValue');return every([i,n,x],impl(lt(i,S),E(ea,eb,i,n),E(ra,rb,i,x),rankExists(pa,pb,c,n,root,x)))}
const enumAt=(k,N,S,a,b,i,n,g='hyp')=>{const [j,w]=vars('enumReadIndex enumReadValue');return invoke([j,w],[lt(j,S),E(a,b,j,w)],conj(lt(0,w),le(w,N),smooth(k,w)),[i,n],['hyp','hyp'],g)}
const rankAt=(pa,pb,c,ea,eb,S,ra,rb,root,i,n,x,g='hyp')=>{const [j,w,z]=vars('rankReadIndex rankReadNum rankReadValue');return invoke([j,w,z],[lt(j,S),E(ea,eb,j,w),E(ra,rb,j,z)],rankExists(pa,pb,c,w,root,z),[i,n,x],['hyp','hyp','hyp'],g)}
// The selected-divisor predicate and smooth predicate are complementary at
// every positive integer. The resulting count partition is an actual PA induction.
{
 const [k,n,p,q]=vars('scK scN scP scQ')
 const bound=invoke([q],[Pr(q),dvd(q,n)],lt(q,k),[p],['hyp','hyp'],right(neg(eq(n,0))))
 const absurdBad=obtain(p,and(sel(k,p),dvd(p,n)),'hyp',unpack([sel(k,p),dvd(p,n)],'hyp',unpack([le(k,p),Pr(p)],'hyp',conflict(p,k,bound,'hyp'))))
 lemma('scope_half_bad_not_smooth',[k,n],[bad(k,n)],neg(smooth(k,n)),intro(absurdBad))
 const badWitness=witness(p,both(both(notLt(p,k,'hyp'),'hyp'),'hyp'))
 const bounds=gen(p,intros(2,['dne',intro(mp(bad(k,n),'hyp',badWitness))]))
 lemma('scope_half_no_bad_smooth',[k,n],[lt(0,n),neg(bad(k,n))],smooth(k,n),both(nonzero(n,'hyp'),bounds))
}
{
 const [k,N,a,b,S,c,d,R,i,x,y,U,V,z]=vars('spK spN spSA spSB spS spRA spRB spR spI spX spY spU spV spZ')
 const sp=smoothCountParts(k,N,a,b,S),rp=roughCountParts(k,N,c,d,R)
 const at=i=>{const [u,v]=vars('partitionReadS partitionReadR');return every([u,v],impl(le(i,N),E(a,b,i,u),E(c,d,i,v),eq(add(u,v),i)))}
 const base=gens([x,y],intros(3,via(add(0,y),congr(z,add(z,y),x,0,sameEntry(a,b,0,x,0)),add(0,0),congr(z,add(0,z),y,0,sameEntry(c,d,0,y,0)),'ring')))
 const [u,v]=vars('partitionOldS partitionOldR')
 const prev=invoke([u,v],[le(i,N),E(a,b,i,u),E(c,d,i,v)],eq(add(u,v),i),[x,y],[weaken(i,N,'hyp'),'hyp','hyp'])
 const sm= smoothCountAt(k,N,a,b,i,x,U), rr=roughCountAt(k,N,c,d,i,y,V)
 const B=bad(k,s(i)),Sm=smooth(k,s(i))
 const noSm=apply('scope_half_bad_not_smooth',[k,s(i)])
 const yesSm=apply('scope_half_no_bad_smooth',[k,s(i)],[posSucc(i),'hyp'])
 const xSame=mp(neg(Sm),right(imp(Sm,eq(U,s(x))),sm),noSm)
 const yInc=mp(B,left(imp(neg(B),eq(V,y)),rr))
 const xInc=mp(Sm,left(imp(neg(Sm),eq(U,x)),sm),yesSm)
 const ySame=mp(neg(B),right(imp(B,eq(V,s(y))),rr))
 const yes=via(add(x,V),congr(z,add(z,V),U,x,xSame),add(x,s(y)),congr(z,add(x,z),V,s(y),yInc),s(add(x,y)),'ring',congr(z,s(z),add(x,y),i,prev))
 const no=via(add(s(x),V),congr(z,add(z,V),U,s(x),xInc),add(s(x),y),congr(z,add(s(x),z),V,y,ySame),s(add(x,y)),'ring',congr(z,s(z),add(x,y),i,prev))
 const step=gens([U,V],intros(3,obtain(x,E(a,b,i,x),readEntry(a,b,i),obtain(y,E(c,d,i,y),readEntry(c,d,i),cases(eq(add(U,V),s(i)),B,yes,no)))))
 const result=invoke([u,v],[le(N,N),E(a,b,N,u),E(c,d,N,v)],eq(add(u,v),N),[S,R],[refl(N),'hyp','hyp'],spec(i,at(i),N,induct(i,base,step)))
 lemma('scope_half_count_partition',[k,N,a,b,S,c,d,R],[smoothCountGraph(k,N,a,b,S),countGraph(k,N,c,d,R)],eq(add(S,R),N),unpack(sp,'hyp',unpack(rp,'hyp',result)))
}
// Every rank of a smooth enumerated n is bounded by 2^(prime count)*sqrt N.
// The rank input supplies only its actual decomposition and mask representation.
{
 const [pa,pb,c,M,k,N,root,ea,eb,S,ra,rb,i,x,n,d,r,ma,mb,ba,bb,m]=vars('rrPA rrPB rrPrimeCount rrPower rrK rrN rrRoot rrEA rrEB rrSmoothCount rrRA rrRB rrI rrX rrNum rrD rrRP rrMA rrMB rrBA rrBB rrMask')
 const ep=smoothEnumParts(k,N,S,ea,eb),rp=rankParts(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,m)
 const en=enumAt(k,N,S,ea,eb,i,n),rd=rankAt(pa,pb,c,ea,eb,S,ra,rb,root,i,n,x)
 const mask=apply('scope_half_mask_bound',[pa,pb,c,d,ma,mb,ba,bb,m,M])
 const rbnd=apply('smooth_root_bound',[s(r),d,n,N,root])
 const final=change(z=>lt(z,mul(M,root)),add(mul(m,root),r),x,sym(),apply('smooth_rank_bound',[m,r,M,root],[mask,rbnd]))
 const body=gens([i,x],intros(2,obtain(n,E(ea,eb,i,n),readEntry(ea,eb,i),
   unpack([lt(0,n),le(n,N),smooth(k,n)],en,
   obtainAll([d,r,ma,mb,ba,bb,m],rankSpec(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,m),rd,unpack(rp,'hyp',final))))))
 lemma('scope_half_smooth_rank_range',[pa,pb,c,M,k,N,root,ea,eb,S,ra,rb],
    [Pow(2,c,M),Root(N,root),smoothEnum(k,N,S,ea,eb),rankGraph(pa,pb,c,ea,eb,S,ra,rb,root)],
    mapsInto(ra,rb,S,mul(M,root)),unpack(ep,'hyp',body))
}

// Equal ranks force equal squarefree parts by full prime-mask coverage, then
// equal square roots and original numbers; original enumeration injectivity
// therefore gives injection of the rank table itself. Everything is in PA.
{
 const [pa,pb,c,k,N,root,ea,eb,S,ra,rb,i,j,x,n,m,d,r,ma,mb,ba,bb,M,e,t,na,nb,ca,cb,T,p,idx,z,w,u,v]=vars('riPA riPB riPrimeCount riK riN riRoot riEA riEB riSmoothCount riRA riRB riI riJ riX riNumA riNumB riD riRP riMA riMB riBA riBB riMaskA riE riTP riNA riNB riCA riCB riMaskB riPrime riPrimeIdx riZ riW riU riV')
 const pp=primeEnumParts(k,c,pa,pb),ep=smoothEnumParts(k,N,S,ea,eb)
 const rd1=rankParts(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,M),rd2=rankParts(pa,pb,c,m,root,x,e,t,na,nb,ca,cb,T)
 const rb1=apply('smooth_root_bound',[s(r),d,n,N,root]),rb2=apply('smooth_root_bound',[s(t),e,m,N,root])
 const rankEq=via(x,sym(),'hyp')
 const ranks=apply('smooth_rank_injective',[M,r,T,t,root],[rb1,rb2,rankEq])
 const maskEq=left(eq(r,t),ranks),rootEq=right(eq(M,T),ranks)
 const dDivN=witness(mul(s(r),s(r)),via(mul(mul(s(r),s(r)),d),'ring','hyp'))
 const eDivM=witness(mul(s(t),s(t)),via(mul(mul(s(t),s(t)),e),'ring','hyp'))
 const coverDE=apply('scope_half_mask_cover',[pa,pb,c,d,e,ma,mb,ba,bb,M,na,nb,ca,cb,T],['hyp','hyp',maskEq])
 const coverED=apply('scope_half_mask_cover',[pa,pb,c,e,d,na,nb,ca,cb,T,ma,mb,ba,bb,M],['hyp','hyp',sym(maskEq)])
 const throughDE=dividesThrough(p,d,n,'hyp',dDivN),throughED=dividesThrough(p,e,m,'hyp',eDivM)
 const nBound=invoke([z],[Pr(z),dvd(z,n)],lt(z,k),[p],['hyp',throughDE],right(neg(eq(n,0))))
 const mBound=invoke([z],[Pr(z),dvd(z,m)],lt(z,k),[p],['hyp',throughED],right(neg(eq(m,0))))
 const findIndex=bound=>invoke([z],[Pr(z),lt(z,k)],ex(w,and(lt(w,c),E(pa,pb,w,z))),[p],['hyp',bound])
 const actualCover=(D,Ee,cover,bound)=>gen(p,intros(2,obtain(idx,and(lt(idx,c),E(pa,pb,idx,p)),findIndex(bound),
   unpack([lt(idx,c),E(pa,pb,idx,p)],'hyp',invoke([u,v],[lt(u,c),E(pa,pb,u,v),dvd(v,D)],dvd(v,Ee),[idx,p],['hyp','hyp','hyp'],cover)))))
 const dEq=apply('smooth_squarefree_unique',[d,e],['hyp','hyp','hyp','hyp',actualCover(d,e,coverDE,nBound),actualCover(e,d,coverED,mBound)])
 const nEq=via(mul(mul(s(r),s(r)),d),sym(),mul(mul(s(t),s(t)),d),congr(z,mul(mul(s(z),s(z)),d),r,t,rootEq),
               mul(mul(s(t),s(t)),e),congr(z,mul(mul(s(t),s(t)),z),d,e,dEq),'hyp')
 const enumEq=invoke([u,v,w],[lt(u,S),lt(v,S),E(ea,eb,u,w),E(ea,eb,v,w)],eq(u,v),[i,j,n],
   ['hyp','hyp','hyp',change(z=>E(ea,eb,j,z),m,n,sym(nEq),'hyp')])
 const en1=enumAt(k,N,S,ea,eb,i,n),en2=enumAt(k,N,S,ea,eb,j,m)
 const data1=rankAt(pa,pb,c,ea,eb,S,ra,rb,root,i,n,x),data2=rankAt(pa,pb,c,ea,eb,S,ra,rb,root,j,m,x)
 const body=gens([i,j,x],intros(4,obtain(n,E(ea,eb,i,n),readEntry(ea,eb,i),
   obtain(m,E(ea,eb,j,m),readEntry(ea,eb,j),
     unpack([lt(0,n),le(n,N),smooth(k,n)],en1,
       unpack([lt(0,m),le(m,N),smooth(k,m)],en2,
         obtainAll([d,r,ma,mb,ba,bb,M],rankSpec(pa,pb,c,n,root,x,d,r,ma,mb,ba,bb,M),data1,
           unpack(rd1,'hyp',obtainAll([e,t,na,nb,ca,cb,T],rankSpec(pa,pb,c,m,root,x,e,t,na,nb,ca,cb,T),data2,
             unpack(rd2,'hyp',enumEq))))))))))
 lemma('scope_half_smooth_rank_injective',[pa,pb,c,k,N,root,ea,eb,S,ra,rb],
   [Root(N,root),primeEnum(k,c,pa,pb),smoothEnum(k,N,S,ea,eb),rankGraph(pa,pb,c,ea,eb,S,ra,rb,root)],injective(ra,rb,S),
   unpack(pp,'hyp',unpack(ep,'hyp',body)))
}
{
 const [pa,pb,c,M,k,N,root,ea,eb,S,ra,rb]=vars('fullSCPrimeA fullSCPrimeB fullSCPrimeCount fullSCPower fullSCK fullSCN fullSCRoot fullSCEnumA fullSCEnumB fullSCS fullSCRankA fullSCRankB')
 const hr=apply('scope_half_smooth_rank_range',[pa,pb,c,M,k,N,root,ea,eb,S,ra,rb])
 const hi=apply('scope_half_smooth_rank_injective',[pa,pb,c,k,N,root,ea,eb,S,ra,rb])
 lemma('scope_half_full_smooth_count_bound',[pa,pb,c,M,k,N,root,ea,eb,S,ra,rb],
  [Pow(2,c,M),Root(N,root),primeEnum(k,c,pa,pb),smoothEnum(k,N,S,ea,eb),rankGraph(pa,pb,c,ea,eb,S,ra,rb,root)],le(S,mul(M,root)),
  mp(injective(ra,rb,S),mp(mapsInto(ra,rb,S,mul(M,root)),use('finite_injection_size',mul(M,root),S,ra,rb),hr),hi))
}

// Complete half-sum graph theorem. All inputs are explicit representations of
// actual finite arithmetic, no already-claimed cardinal bound is assumed.
{
 const [k,c,pa,pb,M,N,root,sa,sb,S,ea,eb,ra,rb,qa,qb,R,fa,fb,F,da,db,wa,wb,D,W,ia,ib,j,u]=vars('hfK hfPrimeCount hfPA hfPB hfPow hfN hfRoot hfSmoothA hfSmoothB hfSmoothCount hfEnumA hfEnumB hfRankA hfRankB hfRoughA hfRoughB hfRoughCount hfFloorA hfFloorB hfFloor hfDenA hfDenB hfNumA hfNumB hfDen hfNum hfInnerA hfInnerB hfI hfValue')
 const L=s(N),B=mul(mul(2,M),M)
 const pGraph=primeEnum(k,c,pa,pb),scGraph=smoothCountGraph(k,N,sa,sb,S),rcGraph=countGraph(k,N,qa,qb,R),enumGraph=smoothEnum(k,N,S,ea,eb)
 const ranks=rankGraph(pa,pb,c,ea,eb,S,ra,rb,root),series=floorSeries(k,N,fa,fb,F),weight=weightGraph(k,L,da,db,wa,wb,D,W)
 const smoothBound=apply('scope_half_full_smooth_count_bound',[pa,pb,c,M,k,N,root,ea,eb,S,ra,rb])
 const smallHalf=apply('scope_reciprocal_smooth_half',[c,M,N,root,S],['hyp','hyp','hyp',smoothBound])
 const partition=apply('scope_half_count_partition',[k,N,sa,sb,S,qa,qb,R])
 const roughBound=apply('scope_full_rough_count_bound',[k,N,qa,qb,R,fa,fb,F])
 const serStep=every([j,u],impl(le(j,N),E(fa,fb,j,u),floorExists(k,j,L,u)))
 const inner=unpack([E(fa,fb,N,F),serStep],'hyp',invoke([j,u],[le(j,N),E(fa,fb,j,u)],floorExists(k,j,L,u),[N,F],[refl(N),'hyp']))
 const rationalBound=obtainAll([ia,ib],floorGraph(k,N,L,ia,ib,F),inner,
   apply('scope_full_rough_weighted_bound',[k,N,ia,ib,F,da,db,wa,wb,D,W]))
 const result=unpack([lt(0,B),eq(N,add(B,B)),le(S,B)],smallHalf,
   apply('scope_reciprocal_half_cancel',[B,N,S,R,F,D,W],['hyp','hyp',partition,'hyp',roughBound,rationalBound]))
 lemma('scope_prime_reciprocal_half_complete_graph',
   [k,c,pa,pb,M,N,root,sa,sb,S,ea,eb,ra,rb,qa,qb,R,fa,fb,F,da,db,wa,wb,D,W],
   [pGraph,Pow(2,c,M),Pow(4,s(c),N),Root(N,root),scGraph,rcGraph,enumGraph,ranks,series,weight],
   le(D,add(W,W)),result)
}
export {smoothCountGraph,smoothEnum,rankGraph}
