// Arithmetic paired-product table row construction for prime progression.
// All states are coded natural numbers; no arbitrary function is a PA variable.
// The six coordinates are (even product, odd product, even exponent sum,
// odd exponent sum, even factor count, odd factor count).
import '../../tools/proofs.mjs';
import {pathToFileURL}from'node:url';
import {v,vars,s,add,mul,eq,lt,le,neg,imp,and,conj,all,every,ex,exists,gen,gens,intro,intros,obtain,obtainAll,unpack,witness,witnesses,pack,both,left,right,have,invoke,lemma,request,apply,use,mp,cases,absurd} from '../../tools/calculus.mjs';
import {power as P,sub as Sub} from '../../tools/graphs.mjs';
import {entry,divides as D,prime as Pr} from '../../tools/sequence.mjs';
import {pair}from'../../tools/matrix.mjs';
import {readPower}from'../../tools/recursion.mjs';
import {readEntry}from'../../tools/entry.mjs';
import {tabulate,tabulated,valid,readValid}from'../../tools/tabulate.mjs';
import {refl,convert,times,weaken,leLt,change}from'../../tools/order.mjs';
import {bound}from'../../tools/prime.mjs';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const [K,a,p,c,b,d,z,w,x,q,C,B,j]=vars('dpK dpA dpP dpCode dpStride dpColumn dpValue dpPower dpSub dpQuot dpNewCode dpNewStride dpIndex');
const six=tag=>vars(Array.from({length:6},(_,i)=>tag+i).join(' '));
const tuple=xs=>xs.reduceRight((r,l)=>pair(l,r));
const shape=z=>{const xs=six('shape');return exists(xs,eq(z,tuple(xs)))};
const combine=(X,Y)=>[mul(X[0],Y[1]),mul(X[1],Y[0]),add(X[2],Y[3]),add(X[3],Y[2]),add(X[4],Y[5]),add(X[5],Y[4])];
const baseTuple=(d,x)=>[x,1,d,0,1,0];
const Base=(a,d,z)=>{const [w,x]=vars('basePow baseSub');return exists([w,x],conj(P(a,d,w),Sub(w,1,x),eq(z,tuple(baseTuple(d,x)))))};
const Eligible=(K,p,d)=>conj(Pr(p),D(p,K),D(p,d));
const eligibleParts=(K,p,d)=>[Pr(p),D(p,K),D(p,d)];
const updateParts=(c,b,p,d,z,q,X,Y)=>[eq(mul(p,q),d),entry(c,b,d,tuple(X)),entry(c,b,q,tuple(Y)),eq(z,tuple(combine(X,Y)))];
const Update=(c,b,p,d,z)=>{const [q]=vars('updateQuot'),X=six('updateLeft'),Y=six('updateRight');return exists([q,...X,...Y],conj(...updateParts(c,b,p,d,z,q,X,Y)))};
const Copy=(c,b,d,z)=>and(entry(c,b,d,z),shape(z));
const Next=(K,p,c,b,d,z)=>and(imp(Eligible(K,p,d),Update(c,b,p,d,z)),imp(neg(Eligible(K,p,d)),Copy(c,b,d,z)));
const Good=(K,c,b)=>valid((_,z)=>shape(z),c,b,s(K));
const baseRow=(a,K,c,b)=>valid((i,z)=>Base(a,i,z),c,b,s(K));
const nextRow=(K,p,c,b,C,B)=>valid((i,z)=>Next(K,p,c,b,i,z),C,B,s(K));

lemma('primitive_dp_base_value_total',[a,d],[],ex(z,Base(a,d,z)),readPower(a,d,w,obtain(x,Sub(w,1,x),use('sub_total',w,1),witness(tuple(baseTuple(d,x)),witnesses([w,x],pack('hyp','hyp','rfl'))))));
lemma('primitive_dp_base_value_shape',[a,d,z],[Base(a,d,z)],shape(z),obtainAll([w,x],conj(P(a,d,w),Sub(w,1,x),eq(z,tuple(baseTuple(d,x)))),'hyp',unpack([P(a,d,w),Sub(w,1,x),eq(z,tuple(baseTuple(d,x)))],'hyp',witnesses(baseTuple(d,x),'hyp'))));
tabulate('primitive_dp_base_tabulate',[a],(i,z)=>Base(a,i,z));
lemma('primitive_dp_base_row_total',[a,K],[],exists([c,b],baseRow(a,K,c,b)),tabulated('primitive_dp_base_tabulate',[a],(i,z)=>Base(a,i,z),s(K),gen(j,intro(apply('primitive_dp_base_value_total',[a,j])))));
lemma('primitive_dp_base_row_good',[a,K,c,b],[baseRow(a,K,c,b)],Good(K,c,b),gens([j,z],intros(2,apply('primitive_dp_base_value_shape',[a,j,z],[readValid((i,z)=>Base(a,i,z),c,b,s(K),j,z)]))));

const readTuple=(K,c,b,d,X,body,h='hyp',good='hyp')=>{const zz=v('readTupleValue');return obtain(zz,entry(c,b,d,zz),readEntry(c,b,d),obtainAll(X,eq(zz,tuple(X)),readValid((_,z)=>shape(z),c,b,s(K),d,zz,h,'hyp',good),have(entry(c,b,d,tuple(X)),change(t=>entry(c,b,d,t),zz,tuple(X),'hyp','hyp'),body)))};
const X=six('activeLeft'),Y=six('activeRight');
const qle=convert(q,d,mul(1,q),mul(p,q),times(1,p,q,q,weaken(1,p,bound(p)),refl(q)),'ring','hyp');
const updated=obtain(q,eq(mul(p,q),d),'hyp',have(lt(q,s(K)),leLt(q,d,s(K),qle,'hyp'),readTuple(K,c,b,d,X,readTuple(K,c,b,q,Y,witness(tuple(combine(X,Y)),both(intro(witnesses([q,...X,...Y],pack('hyp','hyp','hyp','rfl'))),intro(absurd(mp(Eligible(K,p,d),'hyp','hyp')))))))));
const copied=readTuple(K,c,b,d,X,witness(tuple(X),both(intro(absurd(mp(Eligible(K,p,d),'hyp','hyp'))),intro(both('hyp',witnesses(X,'rfl'))))));
lemma('primitive_dp_next_value_total',[K,p,c,b,d],[Good(K,c,b),lt(d,s(K))],ex(z,Next(K,p,c,b,d,z)),cases(ex(z,Next(K,p,c,b,d,z)),Eligible(K,p,d),unpack(eligibleParts(K,p,d),'hyp',updated),copied));
const updateShape=obtainAll([q,...X,...Y],conj(...updateParts(c,b,p,d,z,q,X,Y)),mp(Eligible(K,p,d),left(imp(neg(Eligible(K,p,d)),Copy(c,b,d,z)))) ,unpack(updateParts(c,b,p,d,z,q,X,Y),'hyp',witnesses(combine(X,Y),'hyp')));
const copyShape=right(entry(c,b,d,z),mp(neg(Eligible(K,p,d)),right(imp(Eligible(K,p,d),Update(c,b,p,d,z)))));
lemma('primitive_dp_next_value_shape',[K,p,c,b,d,z],[Next(K,p,c,b,d,z)],shape(z),cases(shape(z),Eligible(K,p,d),updateShape,copyShape));
tabulate('primitive_dp_next_tabulate',[K,p,c,b],(i,z)=>Next(K,p,c,b,i,z));
lemma('primitive_dp_next_row_total',[K,p,c,b],[Good(K,c,b)],exists([C,B],nextRow(K,p,c,b,C,B)),tabulated('primitive_dp_next_tabulate',[K,p,c,b],(i,z)=>Next(K,p,c,b,i,z),s(K),gen(j,intro(apply('primitive_dp_next_value_total',[K,p,c,b,j])))));
lemma('primitive_dp_next_row_good',[K,p,c,b,C,B],[nextRow(K,p,c,b,C,B)],Good(K,C,B),gens([j,z],intros(2,apply('primitive_dp_next_value_shape',[K,p,c,b,j,z],[readValid((i,z)=>Next(K,p,c,b,i,z),C,B,s(K),j,z)]))));
const names=['primitive_dp_base_value_total','primitive_dp_base_row_total','primitive_dp_base_row_good','primitive_dp_next_value_total','primitive_dp_next_value_shape','primitive_dp_next_row_total','primitive_dp_next_row_good'];
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)}const dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}

}

export {tuple,shape,combine,Base,Eligible,Update,Copy,Next,Good,baseRow,nextRow,readTuple};

