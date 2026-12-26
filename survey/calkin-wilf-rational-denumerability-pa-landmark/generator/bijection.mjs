import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp,ap,gap} from '../../tools/calculus.mjs';
import {entry as E,either,divides as D} from '../../tools/sequence.mjs';
import {coprime as C,quotient as Q,remainder as R,even as Ev} from '../../tools/graphs.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,posPred,strict,notLe,notLt,plus,plusLt,times,timesLt,convert,eqLE,unsucc,succLe} from '../../tools/order.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {appendCode,copyEntry} from '../../tools/append.mjs';
import {readBack} from '../../tools/tabulate.mjs';
import {forward,reverse,pos,addCan} from '../../tools/divisibility.mjs';
import {strongInduction} from '../../tools/prime-divisors.mjs';
import {mulCancel} from '../../tools/mod-cancel.mjs';
import {identity} from '../../tools/mod-order.mjs';
import '../../tools/even.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
const [n,a,b,p,c,d,l,A,B,C0,D0,E0,F0,U,V,W,X,Y,Z,i,ni,ai,bi,nj,aj,bj,nn,aa,bb,j,t1,t2,t3,t4,t5,t6]=vars('index numerator denominator parent prevNum prevDen length codeN strideN codeA strideA codeB strideB newCN newSN newCA newSA newCB newSB row ni ai bi nj aj bj otherN otherA otherB j t1 t2 t3 t4 t5 t6');
const oldCodes=[A,B,C0,D0,E0,F0], newCodes=[U,V,W,X,Y,Z];
const L=(n,a,b,p,c,d)=>conj(eq(p,mul(2,n)),eq(c,a),eq(d,add(a,b)));
const RR=(n,a,b,p,c,d)=>conj(eq(p,add(mul(2,n),1)),eq(c,add(a,b)),eq(d,b));
const Child=(n,a,b,p,c,d)=>either(L(n,a,b,p,c,d),RR(n,a,b,p,c,d));
const leftParts=(n,a,b,p,c,d)=>[eq(p,mul(2,n)),eq(c,a),eq(d,add(a,b))];
const rightParts=(n,a,b,p,c,d)=>[eq(p,add(mul(2,n),1)),eq(c,add(a,b)),eq(d,b)];
const splitChild=(n,a,b,p,c,d,goal,leftProof,rightProof)=>cases(goal,L(n,a,b,p,c,d),unpack(leftParts(n,a,b,p,c,d),'hyp',leftProof),unpack(rightParts(n,a,b,p,c,d),mp(neg(L(n,a,b,p,c,d)),'hyp','hyp'),rightProof));
const childLeft=(n,a,b,p,c,d)=>intro(absurd(mp(L(n,a,b,p,c,d),'hyp','hyp')));
const childL=(n,a,b)=>intro(absurd(mp(L(n,a,b,mul(2,n),a,add(a,b)),'hyp',pack('rfl','rfl','rfl'))));
const childR=(n,a,b)=>intro(pack('rfl','rfl','rfl'));
const cells=(codes,i,n,a,b)=>[E(codes[0],codes[1],i,n),E(codes[2],codes[3],i,a),E(codes[4],codes[5],i,b)];
const Rule=(codes,l)=>{const [i,n,a,b,p,c,d]=vars('j rn ra rb pn pa pb');return every([i,n,a,b,p,c,d],impl(lt(i,l),...cells(codes,i,n,a,b),...cells(codes,s(i),p,c,d),Child(n,a,b,p,c,d)))};
const parts=(codes,l,n,a,b)=>[...cells(codes,0,1,1,1),Rule(codes,l),...cells(codes,l,n,a,b)];
const Trace=(l,n,a,b)=>{const codes=vars('cn sn ca sa cb sb');return exists(codes,conj(...parts(codes,l,n,a,b)))};
const CW=(n,a,b)=>{const l=v('path length');return ex(l,Trace(l,n,a,b))};
const unpackTrace=(codes,l,n,a,b,body,proof='hyp')=>obtainAll(codes,conj(...parts(codes,l,n,a,b)),proof,unpack(parts(codes,l,n,a,b),'hyp',body));
const atRule=(codes,l,i,n,a,b,p,c,d,ltProof='hyp',ps=[])=>{const [j,r,u,w,r2,u2,w2]=vars('index row1 row2 row3 next1 next2 next3');return invoke([j,r,u,w,r2,u2,w2],[lt(j,l),...cells(codes,j,r,u,w),...cells(codes,s(j),r2,u2,w2)],Child(r,u,w,r2,u2,w2),[i,n,a,b,p,c,d],[ltProof,...(ps.length?ps:['hyp','hyp','hyp','hyp','hyp','hyp'])])};
const initial=both(witness(0),witness(0));
const vacuous=gens([i,ni,ai,bi,nj,aj,bj],intros(7,absurd(conflict(i,0,'hyp',zero(i)))));
lemma('cw_trace_root',[],[],Trace(0,1,1,1),witnesses([1,1,1,1,1,1],pack(initial,initial,initial,vacuous,initial,initial,initial)));
lemma('cw_trace_zero',[n,a,b],[Trace(0,n,a,b)],conj(eq(n,1),eq(a,1),eq(b,1)),unpackTrace(oldCodes,0,n,a,b,pack(sameEntry(A,B,0,n,1),sameEntry(C0,D0,0,a,1),sameEntry(E0,F0,0,b,1))));
const copy=(j,k,x,h='hyp',p='hyp')=>copyEntry(oldCodes[2*k],oldCodes[2*k+1],newCodes[2*k],newCodes[2*k+1],s(l),j,x,h,p);
const back=(j,k,x,h='hyp')=>readBack(oldCodes[2*k],oldCodes[2*k+1],newCodes[2*k],newCodes[2*k+1],s(l),j,x,'hyp',h,'hyp');
const lastEq=(first,k,expected,actual)=>sameEntry(newCodes[2*k],newCodes[2*k+1],first?l:s(l),actual,expected,
 change(t=>E(newCodes[2*k],newCodes[2*k+1],first?t:s(t),actual),i,l,'hyp','hyp'),first?copy(l,k,expected,refl(s(l))):'hyp');
const lastProof=have(eq(ni,n),lastEq(true,0,n,ni),have(eq(ai,a),lastEq(true,1,a,ai),have(eq(bi,b),lastEq(true,2,b,bi),have(eq(nj,p),lastEq(false,0,p,nj),have(eq(aj,c),lastEq(false,1,c,aj),have(eq(bj,d),lastEq(false,2,d,bj),
 change(t=>Child(t,ai,bi,nj,aj,bj),n,ni,sym(),change(t=>Child(n,t,bi,nj,aj,bj),a,ai,sym(),change(t=>Child(n,a,t,nj,aj,bj),b,bi,sym(),change(t=>Child(n,a,b,t,aj,bj),p,nj,sym(),change(t=>Child(n,a,b,p,t,bj),c,aj,sym(),change(t=>Child(n,a,b,p,c,t),d,bj,sym(),'hyp'))))))))))));
const prevProof=have(lt(i,l),strict(i,l,unsucc(i,l),'hyp'),atRule(oldCodes,l,i,ni,ai,bi,nj,aj,bj,'hyp',[
 back(i,0,ni,ltLe(i,l,s(l),'hyp',use('le_succ',l))),back(i,1,ai,ltLe(i,l,s(l),'hyp',use('le_succ',l))),back(i,2,bi,ltLe(i,l,s(l),'hyp',use('le_succ',l))),
 back(s(i),0,nj,succLe(s(i),l,'hyp')),back(s(i),1,aj,succLe(s(i),l,'hyp')),back(s(i),2,bj,succLe(s(i),l,'hyp'))]));
const newRule=gens([i,ni,ai,bi,nj,aj,bj],intros(7,cases(Child(ni,ai,bi,nj,aj,bj),eq(i,l),lastProof,prevProof)));
const appendThree=appendCode(A,B,s(l),p,U,V,appendCode(C0,D0,s(l),c,W,X,appendCode(E0,F0,s(l),d,Y,Z,witnesses(newCodes,pack(copy(0,0,1,posSucc(l)),copy(0,1,1,posSucc(l)),copy(0,2,1,posSucc(l)),newRule,'hyp','hyp','hyp')))));
lemma('cw_trace_extend',[l,n,a,b,p,c,d],[Trace(l,n,a,b),Child(n,a,b,p,c,d)],Trace(s(l),p,c,d),unpackTrace(oldCodes,l,n,a,b,appendThree));
const prefixRule=gens([i,ni,ai,bi,nj,aj,bj],intros(7,atRule(oldCodes,s(l),i,ni,ai,bi,nj,aj,bj,ltLe(i,l,s(l),'hyp',use('le_succ',l)))));
const peelChild=atRule(oldCodes,s(l),l,p,c,d,n,a,b,refl(s(l)));
const peelTrace=witnesses(oldCodes,pack('hyp','hyp','hyp',prefixRule,'hyp','hyp','hyp'));
const peelProof=obtain(p,E(A,B,l,p),readEntry(A,B,l),obtain(c,E(C0,D0,l,c),readEntry(C0,D0,l),obtain(d,E(E0,F0,l,d),readEntry(E0,F0,l),witnesses([p,c,d],both(peelTrace,peelChild)))));
const Parent=(l,n,a,b)=>{const [p,c,d]=vars('parent prevA prevB');return exists([p,c,d],and(Trace(l,p,c,d),Child(p,c,d,n,a,b)))};
lemma('cw_trace_peel',[l,n,a,b],[Trace(s(l),n,a,b)],Parent(l,n,a,b),unpackTrace(oldCodes,s(l),n,a,b,peelProof));
lemma('cw_root',[],[],CW(1,1,1),witness(0,use('cw_trace_root')));
lemma('cw_extend',[n,a,b,p,c,d],[CW(n,a,b),Child(n,a,b,p,c,d)],CW(p,c,d),obtain(l,Trace(l,n,a,b),'hyp',witness(s(l),apply('cw_trace_extend',[l,n,a,b,p,c,d]))));
const positive=(n,a,b)=>conj(lt(0,n),lt(0,a),lt(0,b),C(a,b));
const baseValid=gens([n,a,b],intro(unpack([eq(n,1),eq(a,1),eq(b,1)],apply('cw_trace_zero',[n,a,b]),change(t=>positive(t,a,b),1,n,sym(),change(t=>positive(1,t,b),1,a,sym(),change(t=>positive(1,1,t),1,b,sym(),pack(posSucc(0),posSucc(0),posSucc(0),gen(t1,intros(2,apply('dvd_one',[t1]))))))))));
const nextLeft=change(t=>positive(t,c,d),mul(2,n),p,sym(),change(t=>positive(mul(2,n),t,d),a,c,sym(),change(t=>positive(mul(2,n),a,t),add(a,b),d,sym(),pack(posMul(2,n,posSucc(1),'hyp'),'hyp',ltLe(0,a,add(a,b),'hyp',witness(b)),gen(t1,intros(2,invoke([t2],[D(t2,a),D(t2,b)],eq(t2,1),[t1],['hyp',apply('dvd_remove_left',[t1,a,b])])))))));
const nextRight=change(t=>positive(t,c,d),add(mul(2,n),1),p,sym(),change(t=>positive(add(mul(2,n),1),t,d),add(a,b),c,sym(),change(t=>positive(add(mul(2,n),1),add(a,b),t),b,d,sym(),pack(convert(1,add(mul(2,n),1),1,s(mul(2,n)),posSucc(mul(2,n))),ltLe(0,a,add(a,b),'hyp',witness(b)),'hyp',gen(t1,intros(2,invoke([t2],[D(t2,a),D(t2,b)],eq(t2,1),[t1],[apply('dvd_remove_right',[t1,a,b]),'hyp'])))))));
lemma('cw_child_valid',[n,a,b,p,c,d],[lt(0,n),lt(0,a),lt(0,b),C(a,b),Child(n,a,b,p,c,d)],positive(p,c,d),splitChild(n,a,b,p,c,d,positive(p,c,d),nextLeft,nextRight));
const Inv=l=>{const [n,a,b]=vars('valid n a b');return every([n,a,b],impl(Trace(l,n,a,b),positive(n,a,b)))};
const hValid=invoke([t1,t2,t3],[Trace(l,t1,t2,t3)],positive(t1,t2,t3),[p,c,d]);
const validStep=gens([n,a,b],intro(obtainAll([p,c,d],and(Trace(l,p,c,d),Child(p,c,d,n,a,b)),apply('cw_trace_peel',[l,n,a,b]),unpack([Trace(l,p,c,d),Child(p,c,d,n,a,b)],'hyp',unpack([lt(0,p),lt(0,c),lt(0,d),C(c,d)],hValid,apply('cw_child_valid',[p,c,d,n,a,b]))))));
lemma('cw_trace_valid',[],[],all(l,Inv(l)),induct(l,baseValid,validStep));
lemma('cw_valid',[n,a,b],[CW(n,a,b)],positive(n,a,b),obtain(l,Trace(l,n,a,b),'hyp',invoke([t1,t2,t3],[Trace(l,t1,t2,t3)],positive(t1,t2,t3),[n,a,b],['hyp'],spec(j,Inv(j),l,use('cw_trace_valid')))));
// Total decoding of every positive index by arithmetic halving, no native search.
const t=v('replacement');
const Decode=n=>{const [a,b]=vars('decoded numerator denominator');return imp(lt(0,n),exists([a,b],CW(n,a,b)))};
const decodeStep=(nn,ih)=>{
 const target=(()=>{const [u,v]=vars('decoded pair');return exists([u,v],CW(nn,u,v))})();
 const root=witnesses([1,1],change(t=>CW(t,1,1),1,nn,sym(),use('cw_root')));
 const stepFor=bit=>{
  const idx=t=>bit?add(mul(2,t),1):mul(2,t),zeroVal=bit?1:0;
  const numEq=bit?via(add(mul(2,p),t1),sym(identity(nn,2,p,t1)),congr(t,add(mul(2,p),t),t1,1,'hyp')):via(add(mul(2,p),t1),sym(identity(nn,2,p,t1)),add(mul(2,p),0),congr(t,add(mul(2,p),t),t1,0,'hyp'),'ring');
  const nZero=via(idx(p),'hyp',idx(0),congr(t,idx(t),p,0,sym()),'ring');
  const positiveP=strict(0,p,zero(p),intro(have(eq(nn,zeroVal),nZero,conflict(1,nn,'hyp',change(t=>le(t,1),zeroVal,nn,sym(),bit?refl(1):zero(1))))));
  const doubleLt=convert(s(p),mul(2,p),s(mul(1,p)),mul(2,p),timesLt(1,2,p,p,refl(2),'hyp',refl(p)));
  const pLt=change(t=>lt(p,t),idx(p),nn,sym(),bit?ltLe(p,mul(2,p),idx(p),doubleLt,change(t=>le(mul(2,p),t),s(mul(2,p)),idx(p),'ring',use('le_succ',mul(2,p)))):doubleLt);
  const ext=bit?witnesses([add(a,b),b],change(t=>CW(t,add(a,b),b),idx(p),nn,sym(),apply('cw_extend',[p,a,b,idx(p),add(a,b),b],['hyp',childR(p,a,b)]))):witnesses([a,add(a,b)],change(t=>CW(t,a,add(a,b)),idx(p),nn,sym(),apply('cw_extend',[p,a,b,idx(p),a,add(a,b)],['hyp',childL(p,a,b)])));
  const decodeResult=mp(lt(0,p),ih(p,pLt),'hyp');
  return have(eq(nn,idx(p)),numEq,have(lt(0,p),positiveP,obtainAll([a,b],CW(p,a,b),decodeResult,ext)));
 };
 const half=obtain(p,Q(nn,2,p),use('quotient_total',nn,2),obtain(t1,R(nn,2,t1),use('remainder_total',nn,2),have(either(eq(t1,0),eq(t1,1)),apply('remainder_two_cases',[nn,t1]),cases(target,eq(t1,0),stepFor(false),have(eq(t1,1),mp(neg(eq(t1,0)),'hyp','hyp'),stepFor(true))))));
 return intro(cases(target,eq(nn,1),root,have(lt(1,nn),strict(1,nn,'hyp',intro(mp(eq(nn,1),'hyp',sym()))),half)));
};
lemma('cw_decode_total',[],[],all(nn,Decode(nn)),strongInduction(Decode,decodeStep));

// Total ranking of every positive coprime pair: strict descent in a+b.
const Rank=m=>{const [u,w,k]=vars('rank numerator denominator rankIndex');return every([u,w],impl(eq(add(u,w),m),lt(0,u),lt(0,w),C(u,w),ex(k,CW(k,u,w))))};
const rankStep=(measure,ih)=>{
 const target=ex(n,CW(n,a,b));
 const coprimeEqual=invoke([t1],[D(t1,a),D(t1,b)],eq(t1,1),[a],[use('divides_self',a),witness(1,via(a,'ring','hyp'))]);
 const root=have(eq(a,1),coprimeEqual,have(eq(b,1),via(a,sym(),'hyp'),witness(1,change(t=>CW(1,t,b),1,a,sym(),change(t=>CW(1,1,t),1,b,sym(),use('cw_root'))))));
 const leftChild=()=>{
  const z=t1;
  const gapPos=strict(0,z,zero(z),intro(mp(eq(a,b),ne(a,b,'hyp'),via(add(a,z),via(add(a,0),'ring',congr(t,add(a,t),0,z,'hyp')),'hyp'))));
  const parentC=gen(t2,intros(2,invoke([t3],[D(t3,a),D(t3,b)],eq(t3,1),[t2],['hyp',change(t=>D(t2,t),add(a,z),b,'hyp',apply('dvd_add',[t2,a,z]))])));
  const smaller=convert(s(add(a,z)),measure,s(b),add(a,b),convert(s(b),add(a,b),s(add(0,b)),add(a,b),plusLt(0,a,b,b,'hyp',refl(b))),['congrS','hyp'], 'hyp');
  const current=ih(add(a,z),smaller);
  const result=invoke([t4,t5],[eq(add(t4,t5),add(a,z)),lt(0,t4),lt(0,t5),C(t4,t5)],ex(n,CW(n,t4,t5)),[a,z],['rfl','hyp',gapPos,parentC],current);
  const ext=obtain(n,CW(n,a,z),result,witness(mul(2,n),change(t=>CW(mul(2,n),a,t),add(a,z),b,'hyp',apply('cw_extend',[n,a,z,mul(2,n),a,add(a,z)],['hyp',childL(n,a,z)]))));
  return gap(z,a,b,ext,weaken(a,b,"hyp"));
 };
 const rightChild=()=>{
  const z=t1;
  const gapPos=strict(0,z,zero(z),intro(mp(eq(b,a),ne(b,a,'hyp'),via(add(b,z),via(add(b,0),'ring',congr(t,add(b,t),0,z,'hyp')),'hyp'))));
  const parentC=gen(t2,intros(2,invoke([t3],[D(t3,a),D(t3,b)],eq(t3,1),[t2],[change(t=>D(t2,t),add(b,z),a,'hyp',apply('dvd_add',[t2,b,z])), 'hyp'])));
  const smaller=convert(s(add(z,b)),measure,s(a),add(a,b),convert(s(a),add(a,b),s(add(0,a)),add(b,a),plusLt(0,b,a,a,'hyp',refl(a))),['congrS',via(add(b,z),'ring','hyp')],'hyp');
  const current=ih(add(z,b),smaller);
  const result=invoke([t4,t5],[eq(add(t4,t5),add(z,b)),lt(0,t4),lt(0,t5),C(t4,t5)],ex(n,CW(n,t4,t5)),[z,b],['rfl',gapPos,'hyp',parentC],current);
  const ext=obtain(n,CW(n,z,b),result,witness(add(mul(2,n),1),change(t=>CW(add(mul(2,n),1),t,b),add(z,b),a,via(add(b,z),'ring','hyp'),apply('cw_extend',[n,z,b,add(mul(2,n),1),add(z,b),b],['hyp',childR(n,z,b)]))));
  return gap(z,b,a,ext,weaken(b,a,"hyp"));
 };
 return gens([a,b],intros(4,cases(target,eq(a,b),root,cases(target,lt(a,b),leftChild(),have(lt(b,a),strict(b,a,notLt(a,b,'hyp'),intro(mp(eq(a,b),'hyp',sym()))),rightChild())))));
};
lemma('cw_rank_measure',[],[],all(nn,Rank(nn)),strongInduction(Rank,rankStep));
lemma('cw_rank_total',[a,b],[lt(0,a),lt(0,b),C(a,b)],ex(n,CW(n,a,b)),invoke([t1,t2],[eq(add(t1,t2),add(a,b)),lt(0,t1),lt(0,t2),C(t1,t2)],ex(n,CW(n,t1,t2)),[a,b],['rfl','hyp','hyp','hyp'],spec(j,Rank(j),add(a,b),use('cw_rank_measure'))));
// The arithmetic children are disjoint and injective in their index and pair coordinates.
const [q,u,w,h,x,y,k]=vars('otherparent othern otherd otherindex outn outd otherlength');
const two=t=>mul(2,t), odd=t=>add(two(t),1), nz2=intro(mp(eq(0,2),ne(0,2,posSucc(1)),sym()));
const eqEven=mulCancel(p,q,2,via(two(p),'ring',n,sym(),h,'hyp',two(q),'hyp','ring'),nz2);
// The mixed parity case would make an odd value divisible by two.
const parityClash=(even,oddIndex,evenOut,oddOut,outEq)=>mp(D(2,odd(oddIndex)),use('nat_two_not_dvd_two_mul_add_one',oddIndex),witness(even,via(evenOut,sym(),oddOut,outEq,'hyp')));
const compareIndexGoal=eq(p,q);
const oddEq=mulCancel(p,q,2,via(two(p),'ring',two(q),addCan(two(p),two(q),1,via(odd(p),'ring',n,sym(),h,'hyp',odd(q),'hyp','ring')),'ring'),nz2);
const cmpIdx=splitChild(p,c,d,n,a,b,compareIndexGoal,
 splitChild(q,u,w,h,x,y,compareIndexGoal,eqEven,absurd(parityClash(p,q,n,h,'hyp'))),
 splitChild(q,u,w,h,x,y,compareIndexGoal,absurd(parityClash(q,p,h,n,sym())),oddEq));
lemma('cw_child_index_parent',[p,c,d,n,a,b,q,u,w,h,x,y],[Child(p,c,d,n,a,b),Child(q,u,w,h,x,y),eq(n,h)],compareIndexGoal,cmpIdx);
const childSmaller=(n,a,b,p,c,d)=>convert(s(a),d,s(add(a,0)),add(a,b),convert(s(add(0,a)),add(b,a),s(add(0,a)),add(b,a),plusLt(0,b,a,a,'hyp',refl(a))),'ring',via(add(a,b),'ring',d,sym()));
const leftOrder=convert(s(a),b,s(c),add(c,d),convert(s(c),add(c,d),s(add(0,c)),add(d,c),plusLt(0,d,c,c,'hyp',refl(c))),congr(t,s(t),a,c),sym());
const rightOrder=convert(s(b),a,s(d),add(c,d),convert(s(d),add(c,d),s(add(0,d)),add(c,d),plusLt(0,c,d,d,'hyp',refl(d))),congr(t,s(t),b,d),sym());
// Side test can be established directly by positive other parent coordinate.
lemma('cw_child_pair_unequal',[p,c,d,n,a,b],[lt(0,c),lt(0,d),Child(p,c,d,n,a,b)],neg(eq(a,b)),splitChild(p,c,d,n,a,b,neg(eq(a,b)),ne(a,b,leftOrder),intro(mp(eq(b,a),ne(b,a,rightOrder),sym()))));
const idxDouble=convert(s(p),two(p),s(mul(1,p)),two(p),timesLt(1,2,p,p,refl(2),'hyp',refl(p)));
lemma('cw_child_index_gt',[p,c,d,n,a,b],[lt(0,p),Child(p,c,d,n,a,b)],lt(p,n),splitChild(p,c,d,n,a,b,lt(p,n),change(t=>lt(p,t),two(p),n,sym(),idxDouble),change(t=>lt(p,t),odd(p),n,sym(),ltLe(p,two(p),odd(p),idxDouble,change(t=>le(two(p),t),s(two(p)),odd(p),'ring',use('le_succ',two(p)))))));
const cmpPairGoal=and(eq(c,u),eq(d,w));
const ll=have(eq(c,u),via(a,sym(),x,'hyp','hyp'),pack('hyp',addCan(d,w,c,via(b,sym(),y,'hyp',add(u,w),'hyp',congr(t,add(t,w),u,c,sym())))));
const rr=have(eq(d,w),via(b,sym(),y,'hyp','hyp'),pack(addCan(c,u,d,via(add(c,d),'ring',a,sym(),x,'hyp',add(u,w),'hyp',add(w,u),'ring',congr(t,add(t,u),w,d,sym()))),'hyp'));
const mix=(lo,ro)=>absurd(conflict(a,b,lo,weaken(b,a,ro)));
const secondRight=convert(s(y),x,s(w),add(u,w),convert(s(w),add(u,w),s(add(0,w)),add(u,w),plusLt(0,u,w,w,'hyp',refl(w))),congr(t,s(t),y,w),sym());
const secondLeft=convert(s(x),y,s(u),add(u,w),convert(s(u),add(u,w),s(add(0,u)),add(w,u),plusLt(0,w,u,u,'hyp',refl(u))),congr(t,s(t),x,u),sym());
const mixedRight=change(t=>lt(b,t),x,a,sym(),change(t=>lt(t,x),y,b,sym(),secondRight));
const mixedLeft=change(t=>lt(a,t),y,b,sym(),change(t=>lt(t,y),x,a,sym(),secondLeft));
const cmpPair=splitChild(p,c,d,n,a,b,cmpPairGoal,
 splitChild(q,u,w,h,x,y,cmpPairGoal,ll, mix(leftOrder,mixedRight)),
 splitChild(q,u,w,h,x,y,cmpPairGoal,absurd(conflict(b,a,rightOrder,weaken(a,b,mixedLeft))),rr));
lemma('cw_child_pair_parent',[p,c,d,n,a,b,q,u,w,h,x,y],[lt(0,c),lt(0,d),lt(0,u),lt(0,w),Child(p,c,d,n,a,b),Child(q,u,w,h,x,y),eq(a,x),eq(b,y)],cmpPairGoal,cmpPair);
const sameOutGoal=and(eq(a,x),eq(b,y));
const sameOutLL=pack(via(c,'hyp',u,'hyp',sym()),via(add(c,d),'hyp',add(u,d),congr(t,add(t,d),c,u),add(u,w),congr(t,add(u,t),d,w),sym()));
const sameOutRR=pack(via(add(c,d),'hyp',add(u,d),congr(t,add(t,d),c,u),add(u,w),congr(t,add(u,t),d,w),sym()),via(d,'hyp',w,'hyp',sym()));
lemma('cw_same_parent_index_pair',[p,c,d,n,a,b,q,u,w,h,x,y],[Child(p,c,d,n,a,b),Child(q,u,w,h,x,y),eq(n,h),eq(c,u),eq(d,w)],sameOutGoal,splitChild(p,c,d,n,a,b,sameOutGoal,splitChild(q,u,w,h,x,y,sameOutGoal,sameOutLL,absurd(parityClash(p,q,n,h,'hyp'))),splitChild(q,u,w,h,x,y,sameOutGoal,absurd(parityClash(q,p,h,n,sym())),sameOutRR)));
const idxBoth=eq(n,h);
lemma('cw_same_parent_pair_index',[p,c,d,n,a,b,q,u,w,h,x,y],[lt(0,c),lt(0,d),lt(0,u),lt(0,w),Child(p,c,d,n,a,b),Child(q,u,w,h,x,y),eq(a,x),eq(b,y),eq(p,q)],idxBoth,splitChild(p,c,d,n,a,b,idxBoth,splitChild(q,u,w,h,x,y,idxBoth,via(two(p),'hyp',two(q),congr(t,two(t),p,q),sym()),mix(leftOrder,mixedRight)),splitChild(q,u,w,h,x,y,idxBoth,absurd(conflict(b,a,rightOrder,weaken(a,b,mixedLeft))),via(odd(p),'hyp',odd(q),congr(t,odd(t),p,q),sym()))));
const Uniq=(n,a,b,h,x,y)=>and(imp(eq(n,h),and(eq(a,x),eq(b,y))),impl(eq(a,x),eq(b,y),eq(n,h)));
const Invariant=l=>{const [n,a,b,h,x,y]=vars('firstindex firstnum firstden secondindex secondnum secondden');return every([n,a,b,h,x,y],impl(Trace(l,n,a,b),CW(h,x,y),Uniq(n,a,b,h,x,y)))};
const hypothesis=(l,p,c,d,h,x,y)=>{const [n,a,b,q,u,w]=vars('fidx fnum fden sidx snum sden');return invoke([n,a,b,q,u,w],[Trace(l,n,a,b),CW(q,u,w)],Uniq(n,a,b,q,u,w),[p,c,d,h,x,y],['hyp','hyp'],'hyp')};
const bothRoot=unpack([eq(n,1),eq(a,1),eq(b,1)],apply('cw_trace_zero',[n,a,b]),unpack([eq(h,1),eq(x,1),eq(y,1)],apply('cw_trace_zero',[h,x,y]),both(intro(pack(via(1,'hyp',sym()),via(1,'hyp',sym()))),intros(2,via(1,'hyp',sym())))));
const tracePos=(l,n,a,b)=>{const [z,nn,aa,bb]=vars('len idx num den');return invoke([nn,aa,bb],[Trace(l,nn,aa,bb)],positive(nn,aa,bb),[n,a,b],['hyp'],spec(z,Inv(z),l,use('cw_trace_valid')))};
const notRootIndex=(p,c,d,n,a,b)=>conflict(p,n,apply('cw_child_index_gt',[p,c,d,n,a,b]),fromEq(n,1,'hyp')); // replace below with n<=p
const contradictIndex=(p,c,d,n,a,b,eqOne)=>conflict(p,n,apply('cw_child_index_gt',[p,c,d,n,a,b]),trans(n,1,p,fromEq(n,1,eqOne),'hyp'));
const firstRoot=unpack([eq(n,1),eq(a,1),eq(b,1)],apply('cw_trace_zero',[n,a,b]),obtainAll([q,u,w],and(Trace(k,q,u,w),Child(q,u,w,h,x,y)),apply('cw_trace_peel',[k,h,x,y]),unpack([Trace(k,q,u,w),Child(q,u,w,h,x,y)],'hyp',unpack([lt(0,q),lt(0,u),lt(0,w),C(u,w)],tracePos(k,q,u,w),both(intro(absurd(contradictIndex(q,u,w,h,x,y,via(n,sym(),'hyp')))),intros(2,absurd(mp(eq(x,y),apply('cw_child_pair_unequal',[q,u,w,h,x,y]),via(a,sym(),1,'hyp',b,sym(),'hyp')))))))));
const secondRoot=unpack([eq(h,1),eq(x,1),eq(y,1)],apply('cw_trace_zero',[h,x,y]),obtainAll([p,c,d],and(Trace(l,p,c,d),Child(p,c,d,n,a,b)),apply('cw_trace_peel',[l,n,a,b]),unpack([Trace(l,p,c,d),Child(p,c,d,n,a,b)],'hyp',unpack([lt(0,p),lt(0,c),lt(0,d),C(c,d)],tracePos(l,p,c,d),both(intro(absurd(contradictIndex(p,c,d,n,a,b,via(h,'hyp','hyp')))),intros(2,absurd(mp(eq(a,b),apply('cw_child_pair_unequal',[p,c,d,n,a,b]),via(x,'hyp',1,'hyp',y,sym(),sym())))))))));
const childUniq=obtainAll([p,c,d],and(Trace(l,p,c,d),Child(p,c,d,n,a,b)),apply('cw_trace_peel',[l,n,a,b]),unpack([Trace(l,p,c,d),Child(p,c,d,n,a,b)],'hyp',obtainAll([q,u,w],and(Trace(k,q,u,w),Child(q,u,w,h,x,y)),apply('cw_trace_peel',[k,h,x,y]),unpack([Trace(k,q,u,w),Child(q,u,w,h,x,y)],'hyp',unpack([lt(0,p),lt(0,c),lt(0,d),C(c,d)],tracePos(l,p,c,d),unpack([lt(0,q),lt(0,u),lt(0,w),C(u,w)],tracePos(k,q,u,w),have(CW(q,u,w),witness(k,'hyp'),unpack([imp(eq(p,q),and(eq(c,u),eq(d,w))),impl(eq(c,u),eq(d,w),eq(p,q))],hypothesis(l,p,c,d,q,u,w),both(
 intro(have(eq(p,q),apply('cw_child_index_parent',[p,c,d,n,a,b,q,u,w,h,x,y]),unpack([eq(c,u),eq(d,w)],mp(eq(p,q),'hyp','hyp'),apply('cw_same_parent_index_pair',[p,c,d,n,a,b,q,u,w,h,x,y])))),
 intros(2,unpack([eq(c,u),eq(d,w)],apply('cw_child_pair_parent',[p,c,d,n,a,b,q,u,w,h,x,y]),have(eq(p,q),ap('hyp',[eq(c,u),'hyp'],[eq(d,w),'hyp']),apply('cw_same_parent_pair_index',[p,c,d,n,a,b,q,u,w,h,x,y]))))
 )))))))));
const secondLength=(firstL,base,step)=>{const z=v('zweite Laenge');return obtain(z,Trace(z,h,x,y),'hyp',cases(Uniq(n,a,b,h,x,y),eq(z,0),have(Trace(0,h,x,y),change(t=>Trace(t,h,x,y),z,0,'hyp','hyp'),base),obtain(k,eq(z,s(k)),posPred(z,strict(0,z,zero(z),intro(mp(eq(z,0),'hyp',sym())))),have(Trace(s(k),h,x,y),change(t=>Trace(t,h,x,y),z,s(k),'hyp','hyp'),step))))};
const baseUniq=gens([n,a,b,h,x,y],intros(2,secondLength(0,bothRoot,firstRoot)));
const stepUniq=gens([n,a,b,h,x,y],intros(2,secondLength(s(l),secondRoot,childUniq)));
lemma('cw_unique_trace',[],[],all(l,Invariant(l)),induct(l,baseUniq,stepUniq));
lemma('cw_unique',[n,a,b,h,x,y],[CW(n,a,b),CW(h,x,y)],Uniq(n,a,b,h,x,y),obtain(l,Trace(l,n,a,b),'hyp',(()=>{const [nn,aa,bb,hh,xx,yy,j]=vars('n a b h x y path');return invoke([nn,aa,bb,hh,xx,yy],[Trace(l,nn,aa,bb),CW(hh,xx,yy)],Uniq(nn,aa,bb,hh,xx,yy),[n,a,b,h,x,y],['hyp','hyp'],spec(j,Invariant(j),l,use('cw_unique_trace')))})()));
const whole=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['cw_root','cw_extend','cw_valid','cw_decode_total','cw_rank_total','cw_child_index_parent','cw_child_pair_parent','cw_child_index_gt','cw_child_pair_unequal','cw_unique'];
lemma('cw_core_bundle',[],[],conj(...ids.map(whole)),pack(...ids.map(x=>use(x))));
const proof=request('cw_core_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,25).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/calkin-wilf175/total-receipt');console.log('retained',installReplayArtifacts(r,'.work/calkin-wilf175/total-receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}}finally{await worker.close()}
