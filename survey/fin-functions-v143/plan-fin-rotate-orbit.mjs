import '../../tools/proofs.mjs';
import {entries,vars,s,add,eq,lt,le,neg,imp,and,conj,all,every,impl,ex,gen,gens,intro,intros,both,pack,left,right,mp,apply,use,have,lemma,request,witness,sym,via,rw,cases,absurd,invoke,induct} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {entry} from '../../tools/sequence.mjs';
import {refl,zero,fromEq,succLe,ltLe,leLt,weaken,notLt,change,strict,ne,conflict,posSucc,cancelLt,plus,convert} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,i,j,x,y,o,z,a,m]=vars('cycleN cycleI cycleJ cycleX cycleY cycleOne cycleZ cycleA cycleM');
const G=(i,j,y)=>and(imp(lt(j,s(i)),R(s(j),s(i),y)),imp(lt(i,j),eq(y,j)));
const Above=(i,j,x)=>and(imp(lt(j,i),eq(x,j)),imp(le(i,j),eq(x,s(j))));
const remBelow=(a,m,h)=>both(intro('rfl'),intro(both(h,witness(0,'ring'))));
const remSelf=m=>both(intro(sym()),intro(both('hyp',witness(1,'ring'))));
const inGraph=(i,j,y,h)=>mp(lt(j,s(i)),left(imp(lt(i,j),eq(y,j))),h);
lemma('fin_cycle_graph_gt',[i,j,y],[G(i,j,y),lt(i,j)],eq(y,j),mp(lt(i,j),right(imp(lt(j,s(i)),R(s(j),s(i),y)))));
lemma('fin_cycle_graph_lt',[i,j,y],[G(i,j,y),lt(j,i)],eq(y,s(j)),apply('remainder_unique',[s(j),s(i),y,s(j)],[inGraph(i,j,y,ltLe(j,i,s(i),'hyp',use('le_succ',i))),remBelow(s(j),s(i),succLe(s(j),i,'hyp'))]));
lemma('fin_cycle_graph_eq',[i,y],[G(i,i,y)],eq(y,0),apply('remainder_unique',[s(i),s(i),y,0],[inGraph(i,i,y,refl(s(i))),remSelf(s(i))]));
const oneBound=leLt(1,s(i),n,succLe(0,i,zero(i)),'hyp');
const oneVal=apply('remainder_unique',[1,n,o,1],['hyp',remBelow(1,n,oneBound)]);
lemma('fin_cycle_graph_addstep',[n,i,o,z],[lt(s(i),n),R(1,n,o),R(add(i,o),n,z)],eq(z,s(i)),have(eq(o,1),oneVal,apply('remainder_unique',[s(i),n,z,s(i)],[change(t=>R(t,n,z),add(i,o),s(i),via(add(i,1),rw(o,1,'hyp','ring'),'ring'),'hyp'),remBelow(s(i),n,'hyp')])));
lemma('fin_cycle_graph_zero',[n,z],[R(0,n,z)],eq(z,0),apply('remainder_zero',[n,z]));
const aboveLeft=mp(lt(j,i),left(imp(le(i,j),eq(x,s(j)))));
const aboveRight=mp(le(i,j),right(imp(lt(j,i),eq(x,j))));
const leftCase=have(eq(x,j),aboveLeft,apply('fin_cycle_graph_lt',[i,j,y],[change(t=>G(i,t,y),x,j,'hyp','hyp'),'hyp']));
const rightCase=have(le(i,j),notLt(j,i),have(eq(x,s(j)),aboveRight,via(x,apply('fin_cycle_graph_gt',[i,x,y],['hyp',change(t=>lt(i,t),s(j),x,sym(),succLe(i,j,'hyp'))]),'hyp')));
lemma('fin_cycle_graph_above',[i,j,x,y],[G(i,x,y),Above(i,j,x)],eq(y,s(j)),cases(eq(y,s(j)),lt(j,i),leftCase,rightCase));
const [l,r,k,d,e,f]=vars('intervalL intervalR intervalK intervalD intervalE intervalF')
const rr=eq(add(l,d),r),kk=eq(add(l,e),k),yy=eq(add(l,f),y),gg=G(d,e,f);
const lBound=(a,b,h)=>change(t=>le(l,t),add(l,a),b,h,convert(l,add(l,a),add(l,0),add(l,a),plus(l,l,0,a,refl(l),zero(a))));
lemma('fin_interval_range_bound',[l,e,k],[kk],le(l,k),lBound(e,k,'hyp'));
lemma('fin_interval_reverse_order',[l,r],[lt(l,r)],neg(le(r,l)),intro(conflict(l,r,'hyp','hyp')));
const shiftedLt=(a,b,u,v)=>cancelLt(a,b,l,change(t=>lt(add(a,l),t),add(l,b),add(b,l),'ring',change(t=>lt(t,add(l,b)),add(l,a),add(a,l),'ring',change(t=>lt(add(l,a),t),v,add(l,b),sym(),change(t=>lt(t,v),u,add(l,a),sym(),'hyp')))));
lemma('fin_interval_shifted_gt',[l,r,k,d,e,f,y],[rr,kk,yy,gg,lt(r,k)],eq(y,k),have(lt(d,e),shiftedLt(d,e,r,k),via(add(l,f),sym(),via(add(l,e),rw(f,e,apply('fin_cycle_graph_gt',[d,e,f]),'ring'),'hyp'))));
const offsetsEq=mp(eq(add(l,d),add(l,e)),use('add_left_cancel',d,e,l),via(r,'hyp',via(k,sym(),sym())));
lemma('fin_interval_shifted_last',[l,r,k,d,e,f,y],[rr,kk,yy,gg,eq(k,r)],eq(y,l),have(eq(d,e),offsetsEq,have(eq(f,0),apply('fin_cycle_graph_eq',[d,f],[change(t=>G(d,t,f),e,d,sym(),'hyp')]),via(add(l,f),sym(),rw(f,0,'hyp','ring')))));
lemma('fin_interval_shifted_lt',[l,r,k,d,e,f,y],[rr,kk,yy,gg,lt(k,r)],eq(y,s(k)),have(lt(e,d),shiftedLt(e,d,k,r),have(eq(f,s(e)),apply('fin_cycle_graph_lt',[d,e,f]),via(add(l,f),sym(),via(add(l,s(e)),rw(f,s(e),'hyp','ring'),change(t=>eq(add(l,s(e)),s(t)),add(l,e),k,'hyp','ring'))))));
const [ca,cb,t,q,u]=vars('orbitCode orbitStride orbitT orbitQ orbitU');
const traceStep=(l,r,n,ca,cb)=>every([q,u],impl(lt(q,n),entry(ca,cb,q,u),le(l,u),lt(u,r),entry(ca,cb,s(q),s(u))));
const startCell=entry(ca,cb,0,l),Step=traceStep(l,r,n,ca,cb);
const PP=t=>impl(le(t,n),le(add(l,t),r),entry(ca,cb,t,add(l,t)));
const orbitBase=intros(2,change(z=>entry(ca,cb,0,z),l,add(l,0),'ring','hyp'));
const orbitIH=invoke([], [le(t,n),le(add(l,t),r)],entry(ca,cb,t,add(l,t)),[],[weaken(t,n,'hyp'),weaken(add(l,t),r,'hyp')]);
const lAddT=convert(l,add(l,t),add(l,0),add(l,t),plus(l,l,0,t,refl(l),zero(t)));
const orbitNext=intros(2,have(lt(t,n),'hyp',have(lt(add(l,t),r),change(z=>le(z,r),add(l,s(t)),s(add(l,t)),'ring','hyp'),
  change(z=>entry(ca,cb,s(t),z),s(add(l,t)),add(l,s(t)),'ring',
    invoke([q,u],[lt(q,n),entry(ca,cb,q,u),le(l,u),lt(u,r)],entry(ca,cb,s(q),s(u)),[t,add(l,t)],['hyp',orbitIH,lAddT,'hyp'])))));
lemma('fin_orbit_trace_induction',[l,r,n,ca,cb],[startCell,Step],all(t,PP(t)),induct(t,orbitBase,orbitNext));
lemma('fin_orbit_trace_endpoint',[l,r,n,ca,cb],[startCell,Step,le(add(l,n),r)],entry(ca,cb,n,add(l,n)),
  invoke([t],[le(t,n),le(add(l,t),r)],entry(ca,cb,t,add(l,t)),[n],[refl(n),'hyp'],apply('fin_orbit_trace_induction',[l,r,n,ca,cb])));
const old=['fin_cycle_graph_gt','fin_cycle_graph_lt','fin_cycle_graph_eq','fin_cycle_graph_addstep','fin_cycle_graph_zero','fin_cycle_graph_above'];const more=['fin_interval_range_bound','fin_interval_reverse_order','fin_interval_shifted_gt','fin_interval_shifted_last','fin_interval_shifted_lt'];const form=k=>{const e=entries.get(k);return every(e.xs,impl(...e.hs,e.goal))};
const id0='fin_cycle_orbit_bundle';lemma(id0,[],[],conj(conj(conj(...old.map(form)),...more.map(form)),form('beta_append'),form('fin_orbit_trace_endpoint')),pack(pack(pack(...old.map(k=>use(k))),...more.map(k=>use(k))),use('beta_append'),use('fin_orbit_trace_endpoint')));
const req=request(id0),known=new Set(json('pa.json').map(r=>r[0]));if(req[2][0]==='library')req[2][1]=req[2][1].filter(r=>!known.has(r[0]));const task=['pa',req[1],'?'],id='fincycleorbit_'+sha(line(task)).slice(0,16),P='Peanlib.CycleOrbitExact.',C='Peanlib.CycleOrbitCF.',I='Peanlib.CycleIntervalCF.',F='Peanlib.CycleRangeExact.',rows=[];
function addRow(name,binders,host,normalizedType){rows.push({name,task,ast:req[1],proof:req[2],id,binders,host:P+host,normalizedType,normalizedOnly:true,finCycleOrbitSupport:true})}
addRow('isCycle_finRotate',['n'],'Peanlib.FinRotateOrbitExact.rotateCycle certificate n',`∀ {n:Nat}, ${C}isCycleCF (Peanlib.FinRotateOrbitExact.rotatePermCF (n+2))`);
addRow('isCycle_finRotate_of_le',['n','h'],'Peanlib.FinRotateOrbitExact.rotateCycleLe certificate h',`∀ {n:Nat}, 2≤n→${C}isCycleCF (Peanlib.FinRotateOrbitExact.rotatePermCF n)`);
for(const r of rows){r.host=r.host.replace(P+'Peanlib.','Peanlib.');Object.assign(r,{finRotateOrbitSupport:true})}
const compact=saveCompactPlan('.work/fin-functions/plans-fin-rotate-orbit.json',rows);console.log(id,compact.expandedSHA256,rows.length,JSON.stringify(req).length);