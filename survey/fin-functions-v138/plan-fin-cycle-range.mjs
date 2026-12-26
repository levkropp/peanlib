import '../../tools/proofs.mjs';
import {entries,vars,s,add,eq,lt,le,neg,imp,and,conj,all,every,impl,ex,gen,gens,intro,intros,both,pack,left,right,mp,apply,use,have,lemma,request,witness,sym,via,rw,cases} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {refl,zero,fromEq,succLe,ltLe,leLt,weaken,notLt,change,strict,ne} from '../../tools/order.mjs';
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
const names=['fin_cycle_graph_gt','fin_cycle_graph_lt','fin_cycle_graph_eq','fin_cycle_graph_addstep','fin_cycle_graph_zero','fin_cycle_graph_above'];const form=k=>{const e=entries.get(k);return every(e.xs,impl(...e.hs,e.goal))};const id0='fin_cycle_range_bundle';lemma(id0,[],[],conj(...names.map(form)),pack(...names.map(k=>use(k))));
const req=request(id0),known=new Set(json('pa.json').map(r=>r[0]));if(req[2][0]==='library')req[2][1]=req[2][1].filter(r=>!known.has(r[0]));const task=['pa',req[1],'?'],id='fincycle_'+sha(line(task)).slice(0,16),P='Peanlib.CycleRangeExact.',C='Peanlib.CycleRangeCF.',rows=[];
function addRow(name,binders,host,normalizedType){rows.push({name,task,ast:req[1],proof:req[2],id,binders,host:P+host,normalizedType,normalizedOnly:true,finCycleRangeSupport:true})}
addRow('Fin.cycleRange_of_gt',['n','i','j','h'],'gt certificate h',`∀ {n:Nat} {i j:Fin n}, i.val < j.val → ${C}cycleFwdCF i j=j`);
addRow('Fin.cycleRange_of_le',['n','i','j','nz','h'],'le certificate h',`∀ {n:Nat} {i j:Fin n} [nz:${P}CleanNZ n], i.val ≤ j.val → ${C}cycleFwdCF j i=if i=j then ${P}zeroCF i else Fin.add i (${P}oneCF i)`);
addRow('Fin.coe_cycleRange_of_le',['n','i','j','h'],'coeLe certificate h',`∀ {n:Nat} {i j:Fin n}, i.val ≤ j.val → (${C}cycleFwdCF j i).val=if i=j then 0 else i.val+1`);
addRow('Fin.cycleRange_of_lt',['n','i','j','nz','h'],'lt certificate h',`∀ {n:Nat} {i j:Fin n} [nz:${P}CleanNZ n], i.val < j.val → ${C}cycleFwdCF j i=Fin.add i (${P}oneCF i)`);
addRow('Fin.coe_cycleRange_of_lt',['n','i','j','h'],'coeLt certificate h',`∀ {n:Nat} {i j:Fin n}, i.val < j.val → (${C}cycleFwdCF j i).val=i.val+1`);
addRow('Fin.cycleRange_of_eq',['n','i','j','nz','h'],'eqCase certificate h',`∀ {n:Nat} {i j:Fin n} [nz:${P}CleanNZ n], i=j → ${C}cycleFwdCF j i=${P}zeroCF i`);
addRow('Fin.cycleRange_self',['n','nz','i'],'self certificate i',`∀ {n:Nat} [nz:${P}CleanNZ n] (i:Fin n), ${C}cycleFwdCF i i=${P}zeroCF i`);
addRow('Fin.cycleRange_apply',['n','nz','i','j'],'applyCases certificate i j',`∀ {n:Nat} [nz:${P}CleanNZ n] (i j:Fin n), ${C}cycleFwdCF i j=if j.val < i.val then Fin.add j (${P}oneCF j) else if j=i then ${P}zeroCF j else j`);
addRow('Fin.cycleRange_succAbove',['n','i','j'],'above certificate i j',`∀ {n:Nat} (i:Fin (n+1)) (j:Fin n), ${C}cycleFwdCF i (${P}aboveCF i j)=j.succ`);
const compact=saveCompactPlan('.work/fin-functions/plans-fin-cycle-range.json',rows);console.log(id,compact.expandedSHA256,rows.length,JSON.stringify(req).length);




