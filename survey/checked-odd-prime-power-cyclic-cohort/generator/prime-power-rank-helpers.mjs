import '../tools/proofs.mjs'
import './prime-cyclic-orders-helpers.mjs'
import './prime-cyclic-lucas-helpers.mjs'
import {Ord,ordPer,ordDvd,positiveOrd} from './prime-cyclic-orders-helpers.mjs'
import {Per,openPer} from './prime-cyclic-period-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,prev,notLt} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,totient as Tot,remainder as R} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd,entry} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower,stepPower} from '../tools/power.mjs'
import {sameMod,msym,mtrans,changeM} from '../tools/modular.mjs'
import {primeSplit,primeC,bound,nonzero,primeNz,nonunit} from '../tools/prime.mjs'
import {commonOne,selfDvd,dividesThrough} from '../tools/euclid.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {moveC,flipC} from '../tools/coprime.mjs'
import {coprimeCount as H} from '../tools/count-graph.mjs'
import {countAt} from '../tools/counting.mjs'
import {countMono,hit} from '../tools/totient.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
import {injective,preimage} from '../tools/finite.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [m,g,n,i,j,x,y,z,w,k,d,r,sr,A,B,t,u,v0,c,target,rank,Z,X]=vars('mod g n i j x y z w k d r otherRank A B t u v c target rank Z X');
const rankBound=(m,x,r,n)=>countMono(m,s(x),m,s(r),n,'hyp',hit(m,x,r), 'hyp');
lemma('primitive_coprime_rank_bound',[m,x,r,n],[lt(x,m),C(m,x),H(m,x,r),Tot(m,n)],lt(r,n),rankBound(m,x,r,n));
const rankBefore=(m,x,y,r,sr)=>countMono(m,s(x),y,s(r),sr,'hyp',hit(m,x,r),'hyp');
lemma('primitive_coprime_rank_lt',[m,x,y,r,sr],[lt(x,y),C(m,x),H(m,x,r),H(m,y,sr)],lt(r,sr),rankBefore(m,x,y,r,sr));
const rankBoth=cases(eq(x,y),eq(x,y),'hyp',cases(eq(x,y),lt(x,y),absurd(mp(lt(r,r),use('lt_irrefl',r),apply('primitive_coprime_rank_lt',[m,x,y,r,r]))),absurd(mp(lt(r,r),use('lt_irrefl',r),apply('primitive_coprime_rank_lt',[m,y,x,r,r],[strict(y,x,notLt(x,y),intro(mp(eq(x,y),'hyp',sym()))),'hyp','hyp','hyp'])))));
lemma('primitive_coprime_rank_inj',[m,x,y,r],[C(m,x),C(m,y),H(m,x,r),H(m,y,r)],eq(x,y),rankBoth);
const periodN=(m,g,n)=>ordPer(m,g,n,n,'hyp',selfDvd(n));
function clash(m,g,n,i,j,x,y){
 const gapNon=nonzero(d,strict(0,d,zero(d),intro(mp(eq(i,j),ne(i,j,'hyp'),via(add(i,d),sym(rw(d,0,'hyp')),'hyp')))));
 const gapPos=pos(d,gapNon);
 const gapLt=leLt(d,j,n,witness(i,via(add(i,d),'ring','hyp')),'hyp');
 const cancel=apply('mod_eq_cancel_coprime',[m,w,1,x],[apply('lucas_power_coprime',[m,g,n,i,x],[periodN(m,g,n),weaken(i,n),'hyp']),
   changeM(m,mul(x,w),mul(x,1),y,x,msym(m,x,y,'hyp'),sym(),'ring')]);
 const per=witness(w,both('hyp',cancel));
 return gap(d,i,j,readPower(g,d,w,have(eq(mul(x,w),y),samePower(g,j,mul(x,w),y,change(t=>P(g,t,mul(x,w)),add(i,d),j,'hyp',sumPower(g,i,d,x,w)),'hyp'),
    conflict(d,n,gapLt,dvdLE(n,d,ordDvd(m,g,n,d,'hyp',per),gapNon)))),weaken(i,j))
}
lemma('primitive_order_power_inj',[m,g,n,i,j,x,y],[Ord(m,g,n),lt(i,n),lt(j,n),P(g,i,x),P(g,j,y),M(m,x,y)],eq(i,j),cases(eq(i,j),eq(i,j),'hyp',cases(eq(i,j),lt(i,j),absurd(clash(m,g,n,i,j,x,y)),absurd(have(lt(j,i),strict(j,i,notLt(i,j),intro(mp(eq(i,j),'hyp',sym()))),have(M(m,y,x),msym(m,x,y),clash(m,g,n,j,i,y,x)))))));
const row=(m,g,n)=>(i,r)=>{const [z,x]=vars('power residue');return exists([z,x],conj(P(g,i,z),R(z,m,x),C(m,x),H(m,x,r),lt(r,n)))};
const Row=row(m,g,n);tabulate('primitive_rank_table',[m,g,n],Row);
const copResid=(m,g,n,i,z,x)=>flipC(x,m,moveC(m,z,x,msym(m,x,z,sameRemainder(z,m,x)),flipC(m,z,apply('lucas_power_coprime',[m,g,n,i,z],[periodN(m,g,n),weaken(i,n),'hyp']))));
const rankTotal=gen(i,intro(readPower(g,i,z,readR(z,m,x,have(C(m,x),copResid(m,g,n,i,z,x),countAt(m,x,r,witness(r,witnesses([z,x],pack('hyp','hyp','hyp','hyp',apply('primitive_coprime_rank_bound',[m,x,r,n],[remBound(z,m,x),'hyp','hyp','hyp']))))))))));
const tableRead=(i,r,z,x,body)=>obtainAll([z,x],conj(P(g,i,z),R(z,m,x),C(m,x),H(m,x,r),lt(r,n)),readValid(Row,A,B,n,i,r),unpack([P(g,i,z),R(z,m,x),C(m,x),H(m,x,r),lt(r,n)],'hyp',body));
const powerRankBound=gens([i,r],intros(2,tableRead(i,r,z,x,'hyp')));
const residuesEq=apply('primitive_coprime_rank_inj',[m,x,y,r]);
const powSame=mtrans(m,z,x,w,msym(m,x,z,sameRemainder(z,m,x)),change(t=>M(m,t,w),y,x,sym(residuesEq),sameRemainder(w,m,y)));
const powerRankInj=gens([i,j,r],intros(4,tableRead(i,r,z,x,tableRead(j,r,w,y,apply('primitive_order_power_inj',[m,g,n,i,j,z,w],['hyp','hyp','hyp','hyp','hyp',powSame])))));
const rankSurj=apply('finite_injective_surjective',[A,B,n],[powerRankBound,powerRankInj]);
const targetEq=apply('primitive_coprime_rank_inj',[m,x,target,rank]);
const targetMod=change(t=>M(m,z,t),x,target,targetEq,msym(m,x,z,sameRemainder(z,m,x)));
const reach=(m,g,n,x)=>{const [i,z]=vars('exponent power');return exists([i,z],conj(lt(i,n),P(g,i,z),M(m,z,x)))};
const findTarget=countAt(m,target,rank,obtain(i,and(lt(i,n),entry(A,B,i,rank)),preimage(A,B,n,n,rank,apply('primitive_coprime_rank_bound',[m,target,rank,n]),rankSurj),unpack([lt(i,n),entry(A,B,i,rank)],'hyp',tableRead(i,rank,z,x,witnesses([i,z],pack('hyp','hyp',targetMod))))));
lemma('scope_primitive_totient_order_reaches',[m,g,n,target],[lt(0,m),Tot(m,n),Ord(m,g,n),lt(target,m),C(m,target)],reach(m,g,n,target),obtainAll([A,B],valid(Row,A,B,n),tabulated('primitive_rank_table',[m,g,n],Row,n,rankTotal),findTarget));

export {reach};
