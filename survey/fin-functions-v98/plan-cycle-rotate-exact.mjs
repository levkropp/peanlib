import '../../tools/proofs.mjs';
import {vars,add,eq,lt,le,and,lemma,apply,request,sym,via,congr,both} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {residuesEqual} from '../../tools/mod-order.mjs';
import {cancelLt,change,ltLe,weaken} from '../../tools/order.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const [m,n,i,j,r,d,x,y,z]=vars('rotateLen rotateN rotateI rotateJ rotateR rotateD rotateX rotateY rotateZ');
const nr=apply('nat_mod_mod_eq',[n,m,r]);
const cm=apply('nat_mod_eq_add_left',[m,r,n,i],[nr]);
lemma('cycle_rotate_reduce',[i,n,m,r,x,y],[R(n,m,r),R(add(i,n),m,x),R(add(i,r),m,y)],eq(x,y),
  sym(residuesEqual(m,add(i,r),add(i,n),y,x,cm,'hyp','hyp')));
const jLess=cancelLt(j,r,d,change(t=>lt(add(j,d),t),m,add(r,d),sym('hyp'),change(t=>lt(t,m),i,add(j,d),via(add(d,j),sym('hyp'),'ring'),'hyp')));
const jBound=ltLe(j,r,m,jLess,weaken(r,m,'hyp'));
const divWrap=apply('division_remainder',[add(i,r),m,1,j],[both(jBound,via(add(m,j),'ring',add(add(r,d),j),congr(z,add(z,j),m,add(r,d),sym('hyp')),add(j,add(r,d)),'ring',add(add(d,j),r),'ring',congr(z,add(z,r),add(d,j),i,'hyp')))]);
lemma('cycle_rotate_wrap',[m,r,d,i,j,x],[lt(i,m),lt(r,m),eq(add(r,d),m),eq(add(d,j),i),R(add(i,r),m,x)],eq(x,j),apply('remainder_unique',[add(i,r),m,x,j],['hyp',divWrap]));
const p=loadPlan('.work/fin-functions/plans-cycle-mod-exact.json')[0],req=['cycle_rotate_reduce','cycle_rotate_wrap'].map(request);
const known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
const script=p=>{if(p[0]!=='library')return p;for(const e of p[1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return p[2]};
const ps=script(p.proof),rs=req.map(r=>script(r[2])),f=req.map(r=>r[1]);
const ast=['and',p.ast,['and',f[0],f[1]]],task=['pa',ast,'?'],proof=['library',[...lib.values()],['both',ps,['both',rs[0],rs[1]]]],id='cyclicrot_'+sha(line(task)).slice(0,16);
const Rr='Peanlib.CycleRotateExact.',M='Peanlib.CycleModExact.',G='Peanlib.CycleRotateGeneralExact.',cc='('+G+'cycleCert certificate)',base='∀ {α:Type u} [DecidableEq α] ',rows=[];
function addRow(name,binders,host,normalizedType=null,ns=Rr){rows.push({...p,name:'List.'+name,task,ast,proof,id,binders,host:ns+host,normalizedType,normalizedOnly:false,rawFirst:true,polymorphic:true,cycleRotateSupport:true,cycleRotateGeneralSupport:true})}
addRow('pmap_next_eq_rotate_one',['α','inst','l','h'],'pmapNext '+cc+' l h');
addRow('pmap_prev_eq_rotate_length_sub_one',['α','inst','l','h'],'pmapPrev '+cc+' l h',base+'(l:List α),l.Nodup → l.pmap ('+M+'prevCF l) (fun _ h=>h)=l.rotate (l.length-1)');
addRow('prev_reverse_eq_next',['α','inst','l','h','a','ha'],'prevReverse '+cc+' l h a ha',base+'(l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),'+M+'prevCF l.reverse a ('+Rr+'reverseMemPlain ha)=l.next a ha');
addRow('next_reverse_eq_prev',['α','inst','l','h','a','ha'],'nextReverse '+cc+' l h a ha',base+'(l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),l.reverse.next a ('+Rr+'reverseMemPlain ha)='+M+'prevCF l a ha');
const rotateBase=base+'{l r:List α} (h:l.IsRotated r),l.Nodup → ∀ {a:α} (ha:a∈l),';
addRow('isRotated_next_eq',['α','inst','l','r','h','hn','a','ha'],'rotatedNext certificate l r h hn a ha',rotateBase+'l.next a ha=r.next a ('+G+'rotatedMemPlain h ha)',G);
addRow('isRotated_prev_eq',['α','inst','l','r','h','hn','a','ha'],'rotatedPrev certificate l r h hn a ha',rotateBase+M+'prevCF l a ha='+M+'prevCF r a ('+G+'rotatedMemPlain h ha)',G);

const c=saveCompactPlan('.work/fin-functions/plans-cycle-rotate-exact.json',rows);console.log('new cyclic arbitrary rotation PA task',id,'expanded SHA',c.expandedSHA256);
