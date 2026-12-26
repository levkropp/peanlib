// Pointwise access and exact recurrence extraction from the β-coded history.
import '../../tools/proofs.mjs';
import {tuple,shape,combine,Base,Eligible,Update,Copy,Next,Good,baseRow,nextRow,readTuple}from'./primitive-table-stage.mjs';
import {RowCode,BaseCode,StepCode,Rule,traceParts}from'./primitive-history-stage.mjs';
import {v,vars,s,mul,eq,lt,neg,imp,and,conj,every,ex,exists,gen,gens,intro,intros,obtain,obtainAll,unpack,witness,witnesses,pack,both,left,right,have,invoke,lemma,request,apply,use,mp,cases,sym,via}from'../../tools/calculus.mjs';
import {pair}from'../../tools/matrix.mjs';
import {entry}from'../../tools/sequence.mjs';
import {readEntry,sameEntry}from'../../tools/entry.mjs';
import {readValid}from'../../tools/tabulate.mjs';
import {prev,unsucc,change}from'../../tools/order.mjs';
import {pathToFileURL}from'node:url';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[a,K,n,h,g,x0,x,i,u,w,j,d,z,c,b,C,B,c1,b1,q]=vars('atA atK atN atCode atStride atInitial atLast atI atU atW atJ atD atZ atRow atB atNextRow atNextB atOtherRow atOtherB atQuot');
const six=tag=>vars(Array.from({length:6},(_,i)=>tag+i).join(' '));const X=six('atLeft'),Y=six('atRight');
const Trace=(a,K,n,h,g,x0,x)=>conj(...traceParts(a,K,n,h,g,x0,x));
const rowParts=(K,u,c,b)=>[eq(u,pair(c,b)),Good(K,c,b)];
const baseParts=(a,K,u,c,b)=>[eq(u,pair(c,b)),baseRow(a,K,c,b)];
const stepParts=(K,p,u,w,c,b,C,B)=>[eq(u,pair(c,b)),eq(w,pair(C,B)),nextRow(K,p,c,b,C,B)];
const cellParts=(h,g,i,d,z,c,b)=>[entry(h,g,i,pair(c,b)),entry(c,b,d,z)];
const Cell=(h,g,i,d,z)=>{const[c,b]=vars('cellCode cellStride');return exists([c,b],conj(...cellParts(h,g,i,d,z,c,b)))};
const atRule=(K,n,h,g,i,u,w,hi='hyp',hu='hyp',hw='hyp')=>{const[j,z0,z1]=vars('atRuleJ atRuleOld atRuleNew');return invoke([j,z0,z1],[lt(j,n),entry(h,g,j,z0),entry(h,g,s(j),z1)],StepCode(K,s(j),z0,z1),[i,u,w],[hi,hu,hw])};
const stateBase=change(t=>RowCode(K,t),x0,u,sameEntry(h,g,0,x0,u,'hyp',change(t=>entry(h,g,t,u),i,0,'hyp','hyp')),apply('primitive_dp_base_code_good',[a,K,x0]));
const stateStep=obtain(j,eq(i,s(j)),prev(i),obtain(w,entry(h,g,j,w),readEntry(h,g,j),apply('primitive_dp_step_code_good',[K,s(j),w,u],[atRule(K,n,h,g,j,w,u,unsucc(s(j),n,change(t=>lt(t,s(n)),i,s(j),'hyp','hyp')),'hyp',change(t=>entry(h,g,t,u),i,s(j),'hyp','hyp'))])));
lemma('primitive_dp_trace_state_good',[a,K,n,h,g,x0,x,i,u],[Trace(a,K,n,h,g,x0,x),lt(i,s(n)),entry(h,g,i,u)],RowCode(K,u),unpack(traceParts(a,K,n,h,g,x0,x),'hyp',cases(RowCode(K,u),eq(i,0),stateBase,stateStep)));
const cellTotal=obtain(u,entry(h,g,i,u),readEntry(h,g,i),obtainAll([c,b],conj(...rowParts(K,u,c,b)),apply('primitive_dp_trace_state_good',[a,K,n,h,g,x0,x,i,u]),unpack(rowParts(K,u,c,b),'hyp',have(entry(h,g,i,pair(c,b)),change(t=>entry(h,g,i,t),u,pair(c,b),'hyp','hyp'),readTuple(K,c,b,d,X,witnesses(X,witnesses([c,b],both('hyp','hyp'))))))));
lemma('primitive_dp_trace_cell_total',[a,K,n,h,g,x0,x,i,d],[Trace(a,K,n,h,g,x0,x),lt(i,s(n)),lt(d,s(K))],exists(X,Cell(h,g,i,d,tuple(X))),cellTotal);
const matchPair=(c,b,C,B,e)=>mp(eq(pair(c,b),pair(C,B)),use('pair_inj',c,b,C,B),e);
const pairFields=(c,b,C,B)=>[eq(c,C),eq(b,B)];
const sameCell=unpack(pairFields(c,b,C,B),matchPair(c,b,C,B,sameEntry(h,g,i,pair(c,b),pair(C,B))),sameEntry(c,b,d,z,w,'hyp',change(t=>entry(c,t,d,w),B,b,sym(),change(t=>entry(t,B,d,w),C,c,sym(),'hyp'))));
lemma('primitive_dp_cell_unique',[h,g,i,d,z,w],[Cell(h,g,i,d,z),Cell(h,g,i,d,w)],eq(z,w),obtainAll([c,b],conj(...cellParts(h,g,i,d,z,c,b)),'hyp',unpack(cellParts(h,g,i,d,z,c,b),'hyp',obtainAll([C,B],conj(...cellParts(h,g,i,d,w,C,B)),'hyp',unpack(cellParts(h,g,i,d,w,C,B),'hyp',sameCell)))));
function tupleMatch(X,Y,e){if(X.length===1)return e;const A=X[0],B=Y[0],xs=X.slice(1),ys=Y.slice(1),xx=tuple(xs),yy=tuple(ys);const parts=[eq(A,B),eq(xx,yy)];return unpack(parts,matchPair(A,xx,B,yy,e),both('hyp',tupleMatch(xs,ys,'hyp')))};
lemma('primitive_dp_tuple_cell_unique',[h,g,i,d,...X,...Y],[Cell(h,g,i,d,tuple(X)),Cell(h,g,i,d,tuple(Y))],conj(...X.map((z,j)=>eq(z,Y[j]))),tupleMatch(X,Y,apply('primitive_dp_cell_unique',[h,g,i,d,tuple(X),tuple(Y)])));
const baseCell=obtainAll([c,b],conj(...cellParts(h,g,0,d,z,c,b)),'hyp',unpack(cellParts(h,g,0,d,z,c,b),'hyp',obtainAll([C,B],conj(...baseParts(a,K,x0,C,B)),'hyp',unpack(baseParts(a,K,x0,C,B),'hyp',unpack(pairFields(c,b,C,B),matchPair(c,b,C,B,via(x0,sameEntry(h,g,0,pair(c,b),x0),'hyp')),readValid((i,z)=>Base(a,i,z),C,B,s(K),d,z,'hyp',change(t=>entry(C,t,d,z),b,B,'hyp',change(t=>entry(t,b,d,z),c,C,'hyp','hyp'))))))));
lemma('primitive_dp_trace_base_value',[a,K,n,h,g,x0,x,d,z],[Trace(a,K,n,h,g,x0,x),lt(d,s(K)),Cell(h,g,0,d,z)],Base(a,d,z),unpack(traceParts(a,K,n,h,g,x0,x),'hyp',baseCell));
const globParts=(h,g,i,p,d,z,q,X,Y)=>[eq(mul(p,q),d),Cell(h,g,i,d,tuple(X)),Cell(h,g,i,q,tuple(Y)),eq(z,tuple(combine(X,Y)))];
const GUpdate=(h,g,i,p,d,z)=>{const[q]=vars('globalQuot'),X=six('globalLeft'),Y=six('globalRight');return exists([q,...X,...Y],conj(...globParts(h,g,i,p,d,z,q,X,Y)))};
const GCopy=(h,g,i,d,z)=>and(Cell(h,g,i,d,z),shape(z));
const GNext=(K,h,g,i,d,z)=>and(imp(Eligible(K,s(i),d),GUpdate(h,g,i,s(i),d,z)),imp(neg(Eligible(K,s(i),d)),GCopy(h,g,i,d,z)));
const globalize= (K,h,g,i,d,z,c,b) => {
 const p=s(i),parts=[eq(mul(p,q),d),entry(c,b,d,tuple(X)),entry(c,b,q,tuple(Y)),eq(z,tuple(combine(X,Y)))];
 const yes=obtainAll([q,...X,...Y],conj(...parts),mp(Eligible(K,p,d),left(imp(neg(Eligible(K,p,d)),Copy(c,b,d,z)))),unpack(parts,'hyp',witnesses([q,...X,...Y],pack('hyp',witnesses([c,b],both('hyp','hyp')),witnesses([c,b],both('hyp','hyp')),'hyp'))));
 const no=unpack([entry(c,b,d,z),shape(z)],mp(neg(Eligible(K,p,d)),right(imp(Eligible(K,p,d),Update(c,b,p,d,z)))),both(witnesses([c,b],both('hyp','hyp')),'hyp'));
 return both(intro(yes),intro(no));
};
const nextEntry=change(t=>entry(C,t,d,z),b1,B,'hyp',change(t=>entry(t,b1,d,z),c1,C,'hyp','hyp'));
const stepRead=have(Next(K,s(i),c,b,d,z),readValid((j,z)=>Next(K,s(i),c,b,j,z),C,B,s(K),d,z,'hyp',nextEntry),globalize(K,h,g,i,d,z,c,b));
const stepMatch=unpack(pairFields(c1,b1,C,B),matchPair(c1,b1,C,B,sameEntry(h,g,s(i),pair(c1,b1),pair(C,B))),stepRead);
const stepObtNext=obtainAll([c1,b1],conj(...cellParts(h,g,s(i),d,z,c1,b1)),'hyp',unpack(cellParts(h,g,s(i),d,z,c1,b1),'hyp',stepMatch));
const stepEntries=have(entry(h,g,i,pair(c,b)),change(t=>entry(h,g,i,t),u,pair(c,b),'hyp','hyp'),have(entry(h,g,s(i),pair(C,B)),change(t=>entry(h,g,s(i),t),w,pair(C,B),'hyp','hyp'),stepObtNext));
const stepCell=obtain(u,entry(h,g,i,u),readEntry(h,g,i),obtain(w,entry(h,g,s(i),w),readEntry(h,g,s(i)),obtainAll([c,b,C,B],conj(...stepParts(K,s(i),u,w,c,b,C,B)),atRule(K,n,h,g,i,u,w),unpack(stepParts(K,s(i),u,w,c,b,C,B),'hyp',stepEntries))));
lemma('primitive_dp_trace_step_value',[a,K,n,h,g,x0,x,i,d,z],[Trace(a,K,n,h,g,x0,x),lt(i,n),lt(d,s(K)),Cell(h,g,s(i),d,z)],GNext(K,h,g,i,d,z),unpack(traceParts(a,K,n,h,g,x0,x),'hyp',stepCell));
const names=['primitive_dp_trace_state_good','primitive_dp_trace_cell_total','primitive_dp_cell_unique','primitive_dp_tuple_cell_unique','primitive_dp_trace_base_value','primitive_dp_trace_step_value'];
export {Trace,Cell,GUpdate,GCopy,GNext,globParts,tupleMatch};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)}const dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}}


