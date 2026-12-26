import './kummer-graph-helpers.mjs'
import {vars,add,s,eq,lt,le,conj,imp,impl,all,every,exists,gens,intro,intros,unpack,obtain,obtainAll,rw,lemma,apply,have,invoke,spec,induct,request,mp} from '../../tools/calculus.mjs'
import {entry as E} from '../../tools/sequence.mjs'
import {division as D,power as P} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,weaken} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [p,n,k,l,i,j,a,b,c,t,qa,qb,qc,bit,d,ra,rb,rc,oa,ob,oc,ot,A,B,C,T,ac,as,bc,bs,cc,cs,tc,ts,u,v,w,x]=vars('p n k len idx j a b c t qA qB qC bit d ra rb rc oldA oldB oldC oldT A B C T ac as bc bs cc cs tc ts u v w x')
const sum=add(n,k),ent=(a,b,c,t,i)=>[E(ac,as,i,a),E(bc,bs,i,b),E(cc,cs,i,c),E(tc,ts,i,t)]
const stepParts=(i,a,b,c,t)=>[P(p,s(i),d),D(n,d,qa,ra),D(k,d,qb,rb),D(sum,d,qc,rc),imp(lt(add(ra,rb),d),eq(bit,0)),imp(le(d,add(ra,rb)),eq(bit,1)),...ent(add(a,qa),add(b,qb),add(c,qc),add(t,bit),s(i))]
const witnesses=[qa,qb,qc,bit,d,ra,rb,rc]
const stepWitness=(i,a,b,c,t)=>exists(witnesses,conj(...stepParts(i,a,b,c,t)))
const traceStep=every([i,a,b,c,t],impl(lt(i,l),...ent(a,b,c,t,i),stepWitness(i,a,b,c,t)))
const inv=(a,b,c,t)=>eq(c,add(add(a,b),t))
const at=i=>{const [a,b,c,t]=vars('aa bb cc tt');return imp(le(i,l),every([a,b,c,t],impl(...ent(a,b,c,t,i),inv(a,b,c,t))))}
const base=intro(gens([a,b,c,t],intros(4,rw(a,0,sameEntry(ac,as,0,a,0),rw(b,0,sameEntry(bc,bs,0,b,0),rw(c,0,sameEntry(cc,cs,0,c,0),rw(t,0,sameEntry(tc,ts,0,t,0))))))))
const oldEntries=ent(oa,ob,oc,ot,i)
const oldInv=invoke([u,v,w,x],ent(u,v,w,x,i),inv(u,v,w,x),[oa,ob,oc,ot],[],mp(le(i,l),'hyp',weaken(i,l)))
const getStep=invoke([u,v,w,x],[lt(i,l),...ent(u,v,w,x,i)],stepWitness(i,u,v,w,x),[oa,ob,oc,ot],[],spec(j,every([u,v,w,x],impl(lt(j,l),...ent(u,v,w,x,j),stepWitness(j,u,v,w,x))),i))
const carryProof=apply('scope_kummer_carry_graph',[n,k,d,qa,qb,qc,ra,rb,rc,bit])
const end=rw(a,add(oa,qa),sameEntry(ac,as,s(i),a,add(oa,qa)),rw(b,add(ob,qb),sameEntry(bc,bs,s(i),b,add(ob,qb)),rw(c,add(oc,qc),sameEntry(cc,cs,s(i),c,add(oc,qc)),rw(t,add(ot,bit),sameEntry(tc,ts,s(i),t,add(ot,bit)),rw(oc,add(add(oa,ob),ot),oldInv,rw(qc,add(add(qa,qb),bit),carryProof))))))
const ext=obtainAll(witnesses,conj(...stepParts(i,oa,ob,oc,ot)),getStep,unpack(stepParts(i,oa,ob,oc,ot),'hyp',end))
const advance=intro(gens([a,b,c,t],intros(4,obtain(oa,oldEntries[0],readEntry(ac,as,i),obtain(ob,oldEntries[1],readEntry(bc,bs,i),obtain(oc,oldEntries[2],readEntry(cc,cs,i),obtain(ot,oldEntries[3],readEntry(tc,ts,i),ext)))))))
const terminal=invoke([a,b,c,t],ent(a,b,c,t,l),inv(a,b,c,t),[A,B,C,T],[],mp(le(l,l),spec(j,at(j),l),refl(l)))
lemma('scope_kummer_aux_closed_graph',[p,n,k,l,A,B,C,T,ac,as,bc,bs,cc,cs,tc,ts],[...ent(0,0,0,0,0),...ent(A,B,C,T,l),traceStep],inv(A,B,C,T),have(all(i,at(i)),induct(i,base,advance),terminal))
const id='scope_kummer_aux_closed_graph',req=request(id),task=[req[0],req[1],'?'],worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,10)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-aux-full'))}}finally{await worker.close()}
