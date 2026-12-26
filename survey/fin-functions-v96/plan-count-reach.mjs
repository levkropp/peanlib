import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,have,both,mp,sym,via,rw,induct,request,cases,absurd,ex,witness,pack,unpack} from '../../tools/calculus.mjs';
import {entry} from '../../tools/sequence.mjs';
import {readEntry,sameEntry} from '../../tools/entry.mjs';
import {refl,zero,fromEq,trans,notLe,weaken,change,eqLE,plus} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [a,b,c,d,n,k,i,j,x,y,z,u,w]=vars('input stride prefix prefixStride length k i j bit value target previous witness');
const E=(i,y)=>entry(c,d,i,y);
const B=(i,y)=>entry(a,b,i,y);
const steps=(()=>{const [i,x,y]=vars("si sx sy");return every([i,x,y],impl(lt(i,n),B(i,x),E(i,y),E(s(i),add(y,x))))})();
const bits=(()=>{const [i,x]=vars("bi bx");return every([i,x],impl(lt(i,n),B(i,x),le(x,1)))})();
const reach=(k,z)=>{const i=v("reachIndex");return ex(i,and(le(i,k),E(i,z)))};
const goal=k=>every([y,z],impl(le(k,n),E(k,y),le(z,y),reach(k,z)));
const base=gens([y,z],intros(3,
  have(eq(y,0),sameEntry(c,d,0,y,0),
    have(eq(z,0),eqLE(z,0,change(t=>le(z,t),y,0,'hyp','hyp'),zero(z)),
      witness(0,both(refl(0),change(t=>E(0,t),0,z,sym(),'hyp')))))));
const stepAt=(k,x,u)=>{const [i,v,w]=vars("si sx sy");return invoke([i,v,w],[lt(i,n),B(i,v),E(i,w)],E(s(i),add(w,v)),[k,x,u])};
const valBit=(k,x)=>{const [i,y]=vars("bi bx");return invoke([i,y],[lt(i,n),B(i,y)],le(y,1),[k,x])};
const recur=(k,u,z)=>{const [y,w]=vars("previousValue desiredValue");return invoke([y,w],[le(k,n),E(k,y),le(w,y)],reach(k,w),[u,z],[weaken(k,n,'hyp'),'hyp','hyp'])};
const earlier=obtain(w,and(le(w,k),E(w,z)),recur(k,u,z),
   unpack([le(w,k),E(w,z)],'hyp',witness(w,both(trans(w,k,s(k),'hyp',use('le_succ',k)),'hyp'))));
const later=have(le(y,s(u)),change(t=>le(t,s(u)),add(u,x),y,sym(),change(t=>le(add(u,x),t),add(u,1),s(u),'ring',plus(u,u,x,1,refl(u),valBit(k,x)))),
    have(eq(y,z),eqLE(y,z,trans(y,s(u),z,'hyp',notLe(z,u,'hyp')),'hyp'),
      witness(s(k),both(refl(s(k)),change(t=>E(s(k),t),y,z,'hyp','hyp')))));
const next=gens([y,z],intros(3,
  obtain(u,E(k,u),readEntry(c,d,k),obtain(x,B(k,x),readEntry(a,b,k),
    have(eq(y,add(u,x)),sameEntry(c,d,s(k),y,add(u,x),'hyp',stepAt(k,x,u)),
       cases(reach(s(k),z),le(z,u),earlier,later))))));
lemma('list_count_prefix_reach',[a,b,c,d,n],[steps,E(0,0),bits],all(k,goal(k)),induct(k,base,next));
const req=request('list_count_prefix_reach');
const p=json('.work/fin-functions/plans-listbool.json')[0],olds=p.proof[0]==='library'?p.proof[1]:[],os=p.proof[0]==='library'?p.proof[2]:p.proof,news=req[2][0]==='library'?req[2][1]:[],ns=req[2][0]==='library'?req[2][2]:req[2];
const known=new Set(json("pa.json").map(e=>e[0])),lib=new Map();for(const e of [...olds,...news].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}
const ast=['and',p.ast,req[1]],task=['pa',ast,'?'],proof=['library',[...lib.values()],['both',os,ns]],id='countreach_'+sha(line(task)).slice(0,16);
const basePlan={...p,task,ast,proof,id,normalizedType:null,normalizedOnly:false,rawFirst:true,polymorphic:true,optionShapeSupport:true,optionReachSupport:true};
const D='Peanlib.OptionReachExact.',rows=[];
function addRow(name,binders,host,normalizedType=null){rows.push({...basePlan,name:'List.'+name,binders,host:D+host,normalizedType})}
addRow('reduceOption_eq_append_iff',['α','l','p','q'],'appendIff certificate l p q');
addRow('reduceOption_eq_nil_iff',['α','l'],'nilIff certificate l');
addRow('reduceOption_replicate_none',['α','n'],'replicateNone certificate n');
addRow('reduceOption_eq_singleton_iff',['α','l','a'],'singletonIff certificate l a');
addRow('reduceOption_eq_concat_iff',['α','l','p','a'],'concatIff certificate l p a');
addRow('reduceOption_mem_iff',['α','l','a'],'memIff certificate a l');
addRow('reduceOption_getElem?_iff',['α','l','a'],'getQReachIff certificate a l','∀ {α:Type u} {l:List (Option α)} {a:α}, (∃ i:Nat, '+D+'readOpt l i=some (some a)) ↔ ∃ i:Nat, '+D+'readOpt l.reduceOption i=some a');
const cpt=saveCompactPlan('.work/fin-functions/plans-option-reach.json',rows);console.log('PA reach task',id,'expanded',cpt.expandedSHA256);
