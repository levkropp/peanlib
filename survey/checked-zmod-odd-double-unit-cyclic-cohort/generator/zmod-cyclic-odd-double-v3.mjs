import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,plusLt,posMul} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,odd as O,even as E} from '../tools/graphs.mjs'
import {either,divides as dvd} from '../tools/sequence.mjs'
import {iff,forward,reverse} from '../tools/divisibility.mjs'
import {fromNoOdd} from '../tools/odd.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {zeroPower,peelPower} from '../tools/power.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,m,a,b,x,y,g,h,k,z,u,w,d,p,q,r,t,A,B,G,H,i,j]=vars('n m a b x y g h k z u w d p q r t A B G H i j');
const D=n=>mul(2,n);
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));
const ux=(m,x,y,p)=>left(conj(lt(y,m),M(m,mul(x,y),1)),p),uy=(m,x,y,p)=>left(M(m,mul(x,y),1),right(lt(x,m),p)),um=(m,x,y,p)=>right(lt(y,m),right(lt(x,m),p));
const fixLt=(a,b)=>witness(b-a-1,'ring');
const modD=(n,a,b,h)=>apply('nat_mod_eq_of_dvd',[n,D(n),a,b],[witness(2,'ring'),h]);
const mod2=(n,a,b,h)=>apply('nat_mod_eq_of_dvd',[2,D(n),a,b],[witness(n,'ring'),h]);
const oM=(a,p='hyp')=>obtain(d,eq(a,add(mul(2,d),1)),p,witnesses([0,d],rw(a,add(mul(2,d),1),'hyp')));
console.log('register odd_mod2_one');lemma('odd_mod2_one',[a],[O(a)],M(2,a,1),oM(a));
const oddM=(a,p)=>apply('odd_mod2_one',[a],[p]);
const cp2=(n,p)=>reverse(C(2,n),O(n),use('nat_coprime_two_left',n),p);
const bothMod=(n,a,b,p,q,odd)=>apply('mod_eq_lcm',[2,n,a,b,D(n)],[p,q,apply('lcm_of_coprime',[2,n],[cp2(n,odd)])]);
const unitC2=(n,a,b,p)=>apply('nat_coprime_of_mul_mod_eq_one',[b,a,2],[mod2(n,mul(a,b),1,um(D(n),a,b,p))]);
const unitOdd=(n,a,b,p)=>forward(C(a,2),O(a),use('nat_coprime_two_right',a),unitC2(n,a,b,p));
const swapUnit=(m,a,b,p)=>pack(uy(m,a,b,p),ux(m,a,b,p),change(t=>M(m,t,1),mul(a,b),mul(b,a),'ring',um(m,a,b,p)));
const nPos=posSucc(0); // supplied from U lift or O
const smallD=(n,a,h)=>ltLe(a,n,D(n),h,witness(n,'ring'));
const bigD=(n,a,h)=>change(t=>lt(add(a,n),t),add(n,n),D(n),'ring',plusLt(a,n,n,n,h,refl(n)));
const oddLift=(n,a,x)=>conj(lt(x,D(n)),M(n,x,a),M(2,x,1));
const evenShift=obtain(d,eq(a,add(d,d)),fromNoOdd(a),obtain(p,eq(n,add(mul(2,p),1)),'hyp',
  witnesses([0,add(d,p)],via(add(add(d,d),n),rw(a,add(d,d),'hyp'),add(add(d,d),add(mul(2,p),1)),rw(n,add(mul(2,p),1),'hyp'),'ring'))));
console.log('register odd_double_lift_residue');lemma('odd_double_lift_residue',[n,a],[O(n),lt(a,n)],ex(x,oddLift(n,a,x)),
  cases(ex(x,oddLift(n,a,x)),O(a),witness(a,pack(smallD(n,a,'hyp'),use('nat_mod_eq_refl',n,a),oddM(a,'hyp'))),
    witness(add(a,n),pack(bigD(n,a,'hyp'),witnesses([0,1],'ring'),evenShift))));
const lift=(n,a,b,x,y)=>conj(U(D(n),x,y),M(n,x,a),M(n,y,b));
const liftX=obtain(x,oddLift(n,a,x),apply('odd_double_lift_residue',[n,a],['hyp',ux(n,a,b,'hyp')]),
  unpack([lt(x,D(n)),M(n,x,a),M(2,x,1)],'hyp',
  obtain(y,oddLift(n,b,y),apply('odd_double_lift_residue',[n,b],['hyp',uy(n,a,b,'hyp')]),
  unpack([lt(y,D(n)),M(n,y,b),M(2,y,1)],'hyp',witnesses([x,y],pack(pack('hyp','hyp',bothMod(n,mul(x,y),1,
    changeM(2,mul(x,y),1,mul(x,y),mul(1,1),apply('nat_mod_eq_mul',[2,x,1,y,1]),'ring','ring'),
    mtrans(n,mul(x,y),mul(a,b),1,apply('nat_mod_eq_mul',[n,x,a,y,b]),um(n,a,b,'hyp')),'hyp')),'hyp','hyp'))))));
console.log('register odd_double_lift_unit');lemma('odd_double_lift_unit',[n,a,b],[O(n),U(n,a,b)],exists([x,y],lift(n,a,b,x,y)),liftX);
const down=(n,a,b,x,y)=>conj(U(n,x,y),M(n,a,x),M(n,b,y));
const downUnitProof=pack(remBound(a,n,x,'hyp','hyp'),remBound(b,n,y,'hyp','hyp'),mtrans(n,mul(x,y),mul(a,b),1,apply('nat_mod_eq_mul',[n,x,a,y,b],[sameRemainder(a,n,x),sameRemainder(b,n,y)]),modD(n,mul(a,b),1,um(D(n),a,b,'hyp'))));
const downWitness=witnesses([x,y],pack(downUnitProof,msym(n,x,a,sameRemainder(a,n,x)),msym(n,y,b,sameRemainder(b,n,y))));
const downX=readR(a,n,x,readR(b,n,y,downWitness));
console.log('register odd_double_reduce_unit');lemma('odd_double_reduce_unit',[n,a,b],[lt(0,n),U(D(n),a,b)],exists([x,y],down(n,a,b,x,y)),downX);
const bothOdd=(n,a,b,x,y,p,q)=>mtrans(2,a,1,x,oddM(a,unitOdd(n,a,b,p)),msym(2,x,1,oddM(x,unitOdd(n,x,y,q))));
console.log('register odd_double_unit_injective');lemma('odd_double_unit_injective',[n,a,b,x,y],[O(n),U(D(n),a,b),U(D(n),x,y),M(n,a,x)],eq(a,x),
  apply('nat_mod_eq_eq_of_lt_of_lt',[D(n),a,x],[bothMod(n,a,x,bothOdd(n,a,b,x,y,'hyp','hyp'),'hyp','hyp'),ux(D(n),a,b,'hyp'),ux(D(n),x,y,'hyp')]));
const PowCong=(m,a,b,k)=>{const [x,y]=vars("px py");return every([x,y],impl(P(a,k,x),P(b,k,y),M(m,x,y)))};
const [px,py]=vars("px py");const powIH=invoke([px,py],[P(a,k,px),P(b,k,py)],M(m,px,py),[u,w]);
const powBase=gens([x,y],intros(2,changeM(m,x,y,1,1,use('nat_mod_eq_refl',m,1),sym(zeroPower(a,x)),sym(zeroPower(b,y)))));
const powStep=gens([x,y],intros(2,peelPower(a,k,x,u,peelPower(b,k,y,w,
    changeM(m,x,y,mul(u,a),mul(w,b),apply('nat_mod_eq_mul',[m,u,w,a,b],[powIH,'hyp']),sym(),sym())))));
console.log('register odd_double_power_cong');lemma('odd_double_power_cong',[m,a,b],[M(m,a,b)],all(k,PowCong(m,a,b,k)),induct(k,powBase,powStep));
const pc=(m,a,b,k,x,y,h,p,q)=>{const [i,j,t]=vars("arg1 arg2 exp");return invoke([i,j],[P(a,k,i),P(b,k,j)],M(m,i,j),[x,y],[p,q],spec(t,PowCong(m,a,b,t),k,apply('odd_double_power_cong',[m,a,b],[h])))};
const powOdd=(n,g,h,k,z)=>{const t=v('exp one');return pc(2,g,1,k,z,1,oddM(g,unitOdd(n,g,h,'hyp')),'hyp',spec(t,P(1,t,1),k,use('power_one_base')))};
const powerPair=(m,g,h,x,k,z)=>either(and(P(g,k,z),M(m,z,x)),and(P(h,k,z),M(m,z,x)));
const reach=(m,g,h,x)=>{const [k,z]=vars('exp result');return exists([k,z],powerPair(m,g,h,x,k,z))};
const CYC=(m)=>{const [g,h,x,y]=vars('gen inv val valInv');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),reach(m,g,h,x)))))};
const downM=(n,base,bBase,z,T,x,X,k)=>mtrans(n,T,z,X,msym(n,z,T,pc(n,base,bBase,k,z,T,'hyp','hyp','hyp')),mtrans(n,z,x,X,modD(n,z,x,'hyp'),'hyp'));
const nPositive=obtain(p,eq(n,add(mul(2,p),1)),'hyp',witness(mul(2,p),via(add(mul(2,p),1),'ring',sym())));
console.log('register odd_double_odd_pos');lemma('odd_double_odd_pos',[n],[O(n)],lt(0,n),nPositive);
const reduce=(n,a,b,G,H,body)=>obtainAll([G,H],down(n,a,b,G,H),apply('odd_double_reduce_unit',[n,a,b],[apply('odd_double_odd_pos',[n]),'hyp']),unpack([U(n,G,H),M(n,a,G),M(n,b,H)],'hyp',body));
const liftUnit=(n,a,b,A,B,body)=>obtainAll([A,B],lift(n,a,b,A,B),apply('odd_double_lift_unit',[n,a,b]),unpack([U(D(n),A,B),M(n,A,a),M(n,B,b)],'hyp',body));
const obtainC=(m,g,h,body)=>obtainAll([g,h],and(U(m,g,h),every([i,j],imp(U(m,i,j),reach(m,g,h,i)))),'hyp',unpack([U(m,g,h),every([i,j],imp(U(m,i,j),reach(m,g,h,i)))],'hyp',body));
// Fresh parameter names when applying the source universal to avoid captures.
const srcReach=(m,g,h,x,y)=>{const [i,j]=vars('srcI srcJ');return invoke([i,j],[U(m,i,j)],reach(m,g,h,i),[x,y])};
const downBranch2=(n,base,bBase,k,z,a,x,sg,pr)=>unpack([P(base,k,z),M(D(n),z,a)],pr,readPower(bBase,k,t,
  witnesses([k,t],sg===0?intro(absurd(mp(and(P(bBase,k,t),M(n,t,x)),'hyp',both('hyp',downM(n,base,bBase,z,t,a,x,k))))):intro(both('hyp',downM(n,base,bBase,z,t,a,x,k))))));
const reachDown=obtainAll([k,z],powerPair(D(n),g,h,A,k,z),srcReach(D(n),g,h,A,B),cases(reach(n,G,H,x),and(P(g,k,z),M(D(n),z,A)),downBranch2(n,g,G,k,z,A,x,0,'hyp'),downBranch2(n,h,H,k,z,A,x,1,mp(neg(and(P(g,k,z),M(D(n),z,A))),'hyp'))));
const positive=obtainC(D(n),g,h,reduce(n,g,h,G,H,witnesses([G,H],both('hyp',gens([x,y],intro(liftUnit(n,x,y,A,B,reachDown)))))));
const upM=(base,bBase,inv,z,T,a,A,k)=>bothMod(n,T,A,mtrans(2,T,1,A,powOdd(n,bBase,inv,k,T),msym(2,A,1,oddM(A,unitOdd(n,A,B,'hyp')))),mtrans(n,T,z,A,pc(n,bBase,base,k,T,z,'hyp','hyp','hyp'),mtrans(n,z,a,A,'hyp',msym(n,A,a,'hyp'))),'hyp');
const upBranch=(base,bBase,inv,k,z,a,A,sg,pr)=>unpack([P(base,k,z),M(n,z,a)],pr,readPower(bBase,k,t,
  witnesses([k,t],sg===0?intro(absurd(mp(and(P(bBase,k,t),M(D(n),t,A)),'hyp',both('hyp',upM(base,bBase,inv,z,t,a,A,k))))):intro(both('hyp',upM(base,bBase,inv,z,t,a,A,k))))));
const reachUp=obtainAll([k,z],powerPair(n,g,h,x,k,z),srcReach(n,g,h,x,y),cases(reach(D(n),G,H,A),and(P(g,k,z),M(n,z,x)),upBranch(g,G,H,k,z,x,A,0,'hyp'),upBranch(h,H,G,k,z,x,A,1,mp(neg(and(P(g,k,z),M(n,z,x))),'hyp'))));
const negative=obtainC(n,g,h,liftUnit(n,g,h,G,H,have(U(D(n),H,G),swapUnit(D(n),G,H,'hyp'),witnesses([G,H],both('hyp',gens([A,B],intro(reduce(n,A,B,x,y,reachUp))))))));
console.log('register odd_double_cyclic');lemma('odd_double_cyclic',[n],[O(n)],iff(CYC(D(n)),CYC(n)),both(intro(positive),intro(negative)));
const inj=every([a,b,x,y],impl(U(D(n),a,b),U(D(n),x,y),M(n,a,x),eq(a,x)));
const ext=every([a,b],imp(U(n,a,b),exists([x,y],lift(n,a,b,x,y))));
const full=conj(inj,ext,iff(CYC(D(n)),CYC(n)));
console.log('register scope_odd_double_cyclic');lemma('scope_odd_double_cyclic',[n],[O(n)],full,pack(gens([a,b,x,y],intros(3,apply('odd_double_unit_injective',[n,a,b,x,y]))),gens([a,b],intro(apply('odd_double_lift_unit',[n,a,b]))),apply('odd_double_cyclic',[n])));
const proof=request(process.argv[3]||'scope_odd_double_cyclic'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);if(process.env.DUMP){const fs=await import('node:fs');fs.writeFileSync(process.env.DUMP,JSON.stringify(proof));process.exit(0)}const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))).slice(0,5000));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
