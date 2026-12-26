// Finite β-coded history of paired-product rows. No unbounded recursion or
// assumed arbitrary table/function variable: every row is actually constructed.
import '../../tools/proofs.mjs';
import {Good,baseRow,nextRow}from'./primitive-table-stage.mjs';
import {v,vars,s,eq,lt,neg,imp,impl,and,conj,every,all,ex,exists,gen,gens,intro,intros,obtain,obtainAll,unpack,witness,witnesses,pack,both,have,invoke,induct,lemma,request,apply,use,mp,cases,absurd,sym}from'../../tools/calculus.mjs';
import {pair}from'../../tools/matrix.mjs';
import {entry}from'../../tools/sequence.mjs';
import {readEntry,sameEntry}from'../../tools/entry.mjs';
import {appendCode,copyEntry}from'../../tools/append.mjs';
import {readBack}from'../../tools/tabulate.mjs';
import {refl,zero,strict,unsucc,succLe,posSucc,conflict,change}from'../../tools/order.mjs';
import {pathToFileURL}from'node:url';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[K,a,p,x,y,c,b,C,B,n,h,H,g,G,x0,i,u,w,j,z]=vars('histK histA histP histX histY histC histB histNewC histNewB histN histCode histNewCode histStride histNewStride histInitial histI histU histW histJ histZ');
const rowParts=(K,x,c,b)=>[eq(x,pair(c,b)),Good(K,c,b)];
const RowCode=(K,x)=>{const[c,b]=vars('rowCode rowStride');return exists([c,b],conj(...rowParts(K,x,c,b)))};
const baseParts=(a,K,x,c,b)=>[eq(x,pair(c,b)),baseRow(a,K,c,b)];
const BaseCode=(a,K,x)=>{const[c,b]=vars('baseCode baseStride');return exists([c,b],conj(...baseParts(a,K,x,c,b)))};
const stepParts=(K,p,x,y,c,b,C,B)=>[eq(x,pair(c,b)),eq(y,pair(C,B)),nextRow(K,p,c,b,C,B)];
const StepCode=(K,p,x,y)=>{const[c,b,C,B]=vars('oldCode oldStride newCode newStride');return exists([c,b,C,B],conj(...stepParts(K,p,x,y,c,b,C,B)))};
lemma('primitive_dp_base_code_total',[a,K],[],ex(x,BaseCode(a,K,x)),obtainAll([c,b],baseRow(a,K,c,b),apply('primitive_dp_base_row_total',[a,K]),witness(pair(c,b),witnesses([c,b],both('rfl','hyp')))));
lemma('primitive_dp_base_code_good',[a,K,x],[BaseCode(a,K,x)],RowCode(K,x),obtainAll([c,b],conj(...baseParts(a,K,x,c,b)),'hyp',unpack(baseParts(a,K,x,c,b),'hyp',witnesses([c,b],both('hyp',apply('primitive_dp_base_row_good',[a,K,c,b]))))));
lemma('primitive_dp_step_code_total',[K,p,x],[RowCode(K,x)],ex(y,StepCode(K,p,x,y)),obtainAll([c,b],conj(...rowParts(K,x,c,b)),'hyp',unpack(rowParts(K,x,c,b),'hyp',obtainAll([C,B],nextRow(K,p,c,b,C,B),apply('primitive_dp_next_row_total',[K,p,c,b]),witness(pair(C,B),witnesses([c,b,C,B],pack('hyp','rfl','hyp')))))));
lemma('primitive_dp_step_code_good',[K,p,x,y],[StepCode(K,p,x,y)],RowCode(K,y),obtainAll([c,b,C,B],conj(...stepParts(K,p,x,y,c,b,C,B)),'hyp',unpack(stepParts(K,p,x,y,c,b,C,B),'hyp',witnesses([C,B],both('hyp',apply('primitive_dp_next_row_good',[K,p,c,b,C,B]))))));
const Rule=(K,n,h,g)=>{const[i,u,w]=vars('row previous following');return every([i,u,w],impl(lt(i,n),entry(h,g,i,u),entry(h,g,s(i),w),StepCode(K,s(i),u,w)))};
const traceParts=(a,K,n,h,g,x0,x)=>[BaseCode(a,K,x0),entry(h,g,0,x0),Rule(K,n,h,g),entry(h,g,n,x),RowCode(K,x)];
const History=(a,K,n,x)=>{const[h,g,x0]=vars('traceCode traceStride initial');return exists([h,g,x0],conj(...traceParts(a,K,n,h,g,x0,x)))};
const initialRule=gens([i,u,w],intros(3,absurd(conflict(i,0,'hyp',zero(i)))));
lemma('primitive_dp_history_start',[a,K,x],[BaseCode(a,K,x)],History(a,K,0,x),appendCode(0,0,0,x,h,g,witnesses([h,g,x],pack('hyp','hyp',initialRule,'hyp',apply('primitive_dp_base_code_good',[a,K,x])))));
const [u0,w0]=vars('historyEarlierU historyEarlierW');
// Explicit old history codes use h,g; avoid shadowing the copy proof argument.
const oldCopy=(i,z,lt,proof)=>copyEntry(h,g,H,G,s(n),i,z,lt,proof);
const uOld=sameEntry(H,G,n,x,u,oldCopy(n,x,refl(s(n)),'hyp'),change(t=>entry(H,G,t,u),i,n,'hyp','hyp'));
const wNew=sameEntry(H,G,s(n),y,w,'hyp',change(t=>entry(H,G,s(t),w),i,n,'hyp','hyp'));
const last=change(t=>StepCode(K,s(t),u,w),n,i,sym(),change(t=>StepCode(K,s(n),t,w),x,u,uOld,change(t=>StepCode(K,s(n),x,t),y,w,wNew,'hyp')));
const oldRule=invoke([j,u0,w0],[lt(j,n),entry(h,g,j,u0),entry(h,g,s(j),w0)],StepCode(K,s(j),u0,w0),[i,u,w],['hyp',readBack(h,g,H,G,s(n),i,u,'hyp','hyp','hyp'),readBack(h,g,H,G,s(n),s(i),w,'hyp',succLe(s(i),n,'hyp'),'hyp')]);
const previous=have(lt(i,n),strict(i,n,unsucc(i,n)),oldRule);
const extended=gens([i,u,w],intros(3,cases(StepCode(K,s(i),u,w),eq(i,n),last,previous)));
const newHist=appendCode(h,g,s(n),y,H,G,witness(y,witnesses([H,G,x0],pack('hyp',oldCopy(0,x0,posSucc(n),'hyp'),extended,'hyp',apply('primitive_dp_step_code_good',[K,s(n),x,y])))));
lemma('primitive_dp_history_step',[a,K,n,x],[History(a,K,n,x)],ex(y,History(a,K,s(n),y)),obtainAll([h,g,x0],conj(...traceParts(a,K,n,h,g,x0,x)),'hyp',unpack(traceParts(a,K,n,h,g,x0,x),'hyp',obtain(y,StepCode(K,s(n),x,y),apply('primitive_dp_step_code_total',[K,s(n),x]),newHist))));
lemma('primitive_dp_history_total',[a,K],[],all(n,ex(x,History(a,K,n,x))),induct(n,obtain(x,BaseCode(a,K,x),apply('primitive_dp_base_code_total',[a,K]),witness(x,apply('primitive_dp_history_start',[a,K,x]))),obtain(x,History(a,K,n,x),'hyp',apply('primitive_dp_history_step',[a,K,n,x]))));
const names=['primitive_dp_base_code_total','primitive_dp_base_code_good','primitive_dp_step_code_total','primitive_dp_step_code_good','primitive_dp_history_start','primitive_dp_history_step','primitive_dp_history_total'];
export {RowCode,BaseCode,StepCode,Rule,History,traceParts};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)}const dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}}


