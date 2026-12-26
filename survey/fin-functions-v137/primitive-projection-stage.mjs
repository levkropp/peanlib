// Project the six-coordinate exact DP history to only its first two product
// coordinates. The original full trace is retained in every projection law.
import '../../tools/proofs.mjs';
import {tuple,combine,Eligible} from './primitive-table-stage.mjs';
import {Trace,Cell,GNext,GUpdate,GCopy,globParts} from './primitive-access-stage.mjs';
import {prodParts} from './primitive-product-stage.mjs';
import {pair} from '../../tools/matrix.mjs';
import {vars,s,add,mul,eq,lt,le,neg,imp,and,conj,every,impl,all,ex,exists,gen,gens,intro,intros,obtain,obtainAll,unpack,witness,witnesses,both,pack,have,left,right,invoke,lemma,apply,use,mp,sym,via,rw} from '../../tools/calculus.mjs';
import {power as P,sub as Sub} from '../../tools/graphs.mjs';
import {trans,change,ltLe} from '../../tools/order.mjs';
import {subEq} from '../../tools/truncated.mjs';
const[a,K,N,H,G,x0,last,i,d,z,w,t,u,k,x,y,A0,A1,B0,B1]=vars('projA projK projN projH projG projInitial projLast projI projD projZ projW projTail projU projK2 projX projY projA0 projA1 projB0 projB1');
const six=tag=>vars(Array.from({length:6},(_,i)=>tag+i).join(' '));const A=six('projLeft'),B=six('projRight');
const tr=Trace(a,K,N,H,G,x0,last),p=s(i),params=[a,K,N,H,G,x0,last];
const code=(x,y,t)=>pair(x,pair(y,t));const tail=X=>tuple(X.slice(2));
const PC=(H,G,i,d,x,y)=>{const t=vars('projectedTail')[0];return ex(t,Cell(H,G,i,d,code(x,y,t)))};
const pc=(i,d,x,y)=>PC(H,G,i,d,x,y);
const proj=(i,d,X)=>witness(tail(X),'hyp');
const first2=(x,y,t,a,b,u,h='hyp')=>{const f=[eq(x,a),eq(pair(y,t),pair(b,u))];return unpack(f,mp(eq(code(x,y,t),code(a,b,u)),use('pair_inj',x,pair(y,t),a,pair(b,u)),h),unpack([eq(y,b),eq(t,u)],mp(eq(pair(y,t),pair(b,u)),use('pair_inj',y,t,b,u),'hyp'),both('hyp','hyp')))};
const updateParts2=(H,G,i,p,d,x,y,u,A0,A1,B0,B1)=>[eq(mul(p,u),d),PC(H,G,i,d,A0,A1),PC(H,G,i,u,B0,B1),eq(x,mul(A0,B1)),eq(y,mul(A1,B0))];
const update2=(H,G,i,p,d,x,y)=>{const[u,a,b,c,e]=vars('pUpdateU pUpdateA pUpdateB pUpdateC pUpdateD');return exists([u,a,b,c,e],conj(...updateParts2(H,G,i,p,d,x,y,u,a,b,c,e)))};
const next2=(K,H,G,i,d,x,y)=>and(imp(Eligible(K,s(i),d),update2(H,G,i,s(i),d,x,y)),imp(neg(Eligible(K,s(i),d)),PC(H,G,i,d,x,y)));
const basePositive=trans(1,a,w,trans(1,2,a,use('le_succ',1),'hyp'),apply('primitive_positive_power_ge_base',[a,d,w],[trans(1,2,a,use('le_succ',1),'hyp'),'hyp','hyp']));
const basePow=change(j=>P(a,d,j),w,add(z,1),via(add(1,z),sym(subEq(w,1,z,basePositive)),'ring'),'hyp');
const baseZPos=left(and(le(z,w),le(w,mul(2,z))),apply('primitive_power_subone_size',[a,d,w,z],['hyp','hyp','hyp','hyp']));
const baseResult=pack(change(j=>P(a,d,add(j,1)),z,x,sym(),basePow),change(j=>lt(0,j),z,x,sym(),baseZPos),'hyp');
const baseParts=[P(a,d,w),Sub(w,1,z),eq(code(x,y,t),tuple([z,1,d,0,1,0]))];
const pbase=obtain(t,Cell(H,G,0,d,code(x,y,t)),'hyp',obtainAll([w,z],conj(...baseParts),apply('primitive_dp_trace_base_value',[...params,d,code(x,y,t)]),unpack(baseParts,'hyp',unpack([eq(x,z),eq(y,1)],first2(x,y,t,z,1,tuple([d,0,1,0])),baseResult))));
lemma('primitive_proj_base',[...params,d,x,y],[tr,le(2,a),lt(0,d),lt(d,s(K)),pc(0,d,x,y)],conj(P(a,d,add(x,1)),lt(0,x),eq(y,1)),pbase);
const parts=globParts(H,G,i,p,d,code(x,y,t),u,A,B),combined=combine(A,B);
const yes=obtainAll([u,...A,...B],conj(...parts),mp(Eligible(K,p,d),left(imp(neg(Eligible(K,p,d)),GCopy(H,G,i,d,code(x,y,t))))),unpack(parts,'hyp',unpack([eq(x,combined[0]),eq(y,combined[1])],first2(x,y,t,combined[0],combined[1],tail(combined)),witnesses([u,A[0],A[1],B[0],B[1]],pack('hyp',proj(i,d,A),proj(i,u,B),'hyp','hyp')))));
const no=unpack([Cell(H,G,i,d,code(x,y,t)),(function(){const S=six('projShape');return exists(S,eq(code(x,y,t),tuple(S)))})()],mp(neg(Eligible(K,p,d)),right(imp(Eligible(K,p,d),GUpdate(H,G,i,p,d,code(x,y,t))))),witness(t,'hyp'));
const pstep=obtain(t,Cell(H,G,s(i),d,code(x,y,t)),'hyp',have(GNext(K,H,G,i,d,code(x,y,t)),apply('primitive_dp_trace_step_value',[...params,i,d,code(x,y,t)]),both(intro(yes),intro(no))));
lemma('primitive_proj_step',[...params,i,d,x,y],[tr,lt(i,N),lt(d,s(K)),pc(s(i),d,x,y)],next2(K,H,G,i,d,x,y),pstep);
const getProd=(i,d,A)=>{const[i0,d0]=vars('projProdI projProdD'),Z=six('projProdZ');return invoke([i0,d0,...Z],[lt(i0,s(N)),lt(0,d0),lt(d0,s(K)),Cell(H,G,i0,d0,tuple(Z))],conj(...prodParts(a,Z)),[i,d,...A],[],apply('primitive_dp_product_bounds',params))};
const posProof=obtain(t,Cell(H,G,i,d,code(x,y,t)),'hyp',obtainAll(A,Cell(H,G,i,d,tuple(A)),apply('primitive_dp_trace_cell_total',[...params,i,d]),unpack([eq(x,A[0]),eq(y,A[1])],first2(x,y,t,A[0],A[1],tail(A),apply('primitive_dp_cell_unique',[H,G,i,d,code(x,y,t),tuple(A)])),unpack(prodParts(a,A),getProd(i,d,A),both(change(j=>lt(0,j),A[0],x,sym(),'hyp'),change(j=>lt(0,j),A[1],y,sym(),'hyp'))))));
lemma('primitive_proj_pos',[...params,i,d,x,y],[tr,le(2,a),lt(i,s(N)),lt(0,d),lt(d,s(K)),pc(i,d,x,y)],and(lt(0,x),lt(0,y)),posProof);
export {PC,update2,updateParts2,next2,proj,code,tail};

