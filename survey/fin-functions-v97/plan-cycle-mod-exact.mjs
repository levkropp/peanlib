import '../../tools/division.mjs';
import {vars,v,add,eq,lt,lemma,request,apply,both,intro,witness,sym,rw} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,m,r]=vars('index modulus residue');
lemma('cycle_mod_small',[n,m,r],[R(n,m,r),lt(n,m)],eq(r,n),
  apply('remainder_unique',[n,m,r,n],['hyp',both(intro('rfl'),intro(both('hyp',witness(0,'ring'))))]));
lemma('cycle_mod_self',[m,r],[R(m,m,r),lt(0,m)],eq(r,0),
  apply('remainder_unique',[m,m,r,0],['hyp',both(intro(sym()),intro(both('hyp',witness(1,'ring'))))]));
lemma('cycle_mod_add_once',[n,m,r],[R(add(n,m),m,r),lt(n,m)],eq(r,n),
  apply('remainder_unique',[add(n,m),m,r,n],['hyp',both(intro(rw(m,0,'hyp','ring')),intro(both('hyp',witness(1,'ring'))))]));
const p=json('.work/fin-functions/plans-chain-reverse-exact.json')[0];
const req=['cycle_mod_small','cycle_mod_self','cycle_mod_add_once'].map(request),known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
const script=p=>{if(p[0]!=='library')return p;for(const e of p[1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}return p[2]};
const ps=script(p.proof),rs=req.map(r=>script(r[2])),f=req.map(r=>r[1]);
const ast=['and',p.ast,['and',f[0],['and',f[1],f[2]]]],task=['pa',ast,'?'],proof=['library',[...lib.values()],['both',ps,['both',rs[0],['both',rs[1],rs[2]]]]],id='cyclicmod_'+sha(line(task)).slice(0,16);
const N='Peanlib.CycleNextExact.',M='Peanlib.CycleModExact.',rc='('+M+'rangeCert certificate)',rows=[];
const base='∀ {α:Type u} [DecidableEq α] ';
function addRow(name,b,host,t=null,ns=M){rows.push({...p,name:'List.'+name,task,ast,proof,id,binders:b,host:ns+host,normalizedType:t,normalizedOnly:false,rawFirst:true,polymorphic:true,cycleNextSupport:true,cycleModSupport:true,tupleRepeatSupport:true})}
function addNative(name,b,h,t=null){addRow(name,b,h,t,N)}
addNative('mem_of_nextOr_ne',['α','inst','l','a','d','h'],'memOfNextOr '+rc+' a d l h');
addNative('nextOr_mem',['α','inst','l','a','d','h'],'nextOrMem '+rc+' a d l h');
addNative('nextOr_eq_nextOr_of_mem_dropLast',['α','inst','l','a','d','e','h'],'nextOrEqDefault '+rc+' a d e l h');
addNative('nextOr_concat',['α','inst','l','a','d','h'],'nextOrAppend '+rc+' a d l h');
addNative('nextOr_eq_getElem?_idxOf_succ_of_mem_dropLast',['α','inst','l','a','h','d'],'nextOrOpt '+rc+' a d l h',base+'{l:List α} {a:α}, a∈l.dropLast → ∀ d:α, some (l.nextOr a d)='+N+'readOpt l (l.idxOf a+1)');
addNative('nextOr_eq_getElem_idxOf_succ_of_mem_dropLast',['α','inst','l','a','h','d'],'nextOrAt '+rc+' a d l h',base+'{l:List α} {a:α} (h:a∈l.dropLast) (d:α),l.nextOr a d=l.get ⟨l.idxOf a+1,'+N+'dropLastBoundPlain a l h⟩');
addNative('nextOr_infix_of_mem_dropLast',['α','inst','l','a','h','d'],'nextOrInfix '+rc+' a d l h');
addNative('nextOr_getLast_of_notMem_dropLast',['α','inst','l','hn','h','d'],'nextOrLast '+rc+' l hn h d');
addNative('next_getLast_eq_head_of_notMem_dropLast',['α','inst','l','hn','h'],'nextLast '+rc+' l hn h',base+'{l:List α} (hn:l≠[]),l.getLast hn∉l.dropLast → l.next (l.getLast hn) ('+N+'lastMember l hn)=l.head hn');
addNative('next_mem',['α','inst','l','a','h'],'nextMem '+rc+' a l h');
addRow('next_eq_getElem',['α','inst','l','a','ha'],'nextIndex certificate a l ha',base+'{l:List α} {a:α} (ha:a∈l),l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ ('+N+'lengthPos ha)⟩');
const nextAt=base+'(l:List α),l.Nodup → ∀ (i:Nat) (hi:i<l.length), ';
addRow('next_getElem',['α','inst','l','h','i','hi'],'nextAtIndex certificate l h i hi',nextAt+'l.next (l.get ⟨i,hi⟩) ('+N+'getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩');
addRow('next_getLast_eq_head',['α','inst','l','hn','h'],'nextLastNodup certificate l hn h',base+'(l:List α) (hn:l≠[]),l.Nodup → l.next (l.getLast hn) ('+N+'lastMember l hn)=l.head hn');
addNative("next_cons_cons_eq'",['α','inst','l','a','b','z','h','e'],"nextConsEq' "+rc+' a b z l h e');
addNative('next_cons_cons_eq',['α','inst','l','a','z','h'],'nextConsEq '+rc+' a z l h');
addNative('next_cons_eq_next_of_mem_dropLast',['α','inst','l','a','h','b','hne'],'nextConsShift '+rc+' a b l h hne',base+'(l:List α) (a:α) (h:a∈l.dropLast) (b:α),a≠b → (b::l).next a (.tail b ('+N+'memDropLastNative h))=l.next a ('+N+'memDropLastNative h)');
addNative('next_cons_concat',['α','inst','l','a','b','hne','h','ha'],'nextConcat '+rc+' a b l hne h ha',base+'(l:List α) (a b:α),a≠b → a∉l → ∀ h:a∈b::l++[a],(b::l++[a]).next a h=b');
addNative('next_getLast_cons',['α','inst','l','a','ha','b','hh','hne','he','hn'],'nextGetLastCons '+rc+' a b l ha hh hne he hn',base+'(l:List α) (a:α) (ha:a∈l) (b:α) (hh:a∈b::l),a≠b → a=(b::l).getLast (fun e=>nomatch e) → l.Nodup → (b::l).next a hh=b');
const vp=base+'{l:List α} {a:α} (ha:a∈l),a≠l.head ('+N+'nonemptyOfMem ha) → ';
addRow('prev_eq_getElem?_idxOf_pred_of_ne_head',['α','inst','l','a','ha','hne'],'prevAtOptHead certificate a l ha hne',vp+'some ('+M+'prevCF l a ha)='+N+'readOpt l (l.idxOf a-1)');
addRow('prev_eq_getElem_idxOf_pred_of_ne_head',['α','inst','l','a','ha','hne'],'prevAtPredHead certificate a l ha hne',vp+M+'prevCF l a ha=l.get ⟨l.idxOf a-1,'+M+'predBoundPlain a l ha⟩');
addRow('prev_mem',['α','inst','l','a','h'],'prevMem certificate a l h',base+'(l:List α) (a:α) (h:a∈l),'+M+'prevCF l a h∈l');
addRow('prev_eq_getElem',['α','inst','l','a','ha'],'prevIndex certificate a l ha',base+'{l:List α} {a:α} (ha:a∈l),'+M+'prevCF l a ha=l.get ⟨(l.idxOf a+(l.length-1))%l.length,Nat.mod_lt _ ('+N+'lengthPos ha)⟩');
addRow('prev_getElem',['α','inst','l','h','i','hi'],'prevAtIndex certificate l h i hi',nextAt+M+'prevCF l (l.get ⟨i,hi⟩) ('+N+'getMem l i hi)=l.get ⟨(i+(l.length-1))%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩');
addRow('prev_infix_of_mem_tail',['α','inst','l','a','ha','hne'],'prevInfix certificate a l ha hne',vp+'(['+M+'prevCF l a ha,a]:List α).IsInfix l');
const inv=base+'(l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),';
addRow('prev_next',['α','inst','l','h','a','ha'],'prevNext certificate l h a ha',inv+M+'prevCF l (l.next a ha) ('+N+'nextMemPlain a l ha)=a');
addRow('next_prev',['α','inst','l','h','a','ha'],'nextPrev certificate l h a ha',inv+'l.next ('+M+'prevCF l a ha) ('+M+'prevMemPlain a l ha)=a');
const prevConsBase=base+'(l:List α) (a b:α) (h:a∈b::l),a=b → ';
addRow("prev_getLast_cons'",['α','inst','l','a','b','h','e'],"prevHeadPA' certificate a b l h e",prevConsBase+M+'prevCF (b::l) a h=(b::l).getLast (fun e=>nomatch e)');
addRow('prev_getLast_cons',['α','inst','l','a','h'],'prevHeadPA certificate a l h',base+'(l:List α) (a:α) (h:a∈a::l),'+M+'prevCF (a::l) a h=(a::l).getLast (fun e=>nomatch e)');
addRow('prev_head_eq_getLast',['α','inst','l','hn'],'prevHeadValue certificate l hn ('+N+'headMember l hn)',base+'(l:List α) (hn:l≠[]),'+M+'prevCF l (l.head hn) ('+N+'headMember l hn)=l.getLast hn');
const p3=base+'(l:List α) (a b z:α) (h:a∈b::z::l),';
addRow("prev_cons_cons_eq'",['α','inst','l','a','b','z','h','e'],"prevHeadPA' certificate a b (z::l) h e",p3+' a=b → '+M+'prevCF (b::z::l) a h=(z::l).getLast (fun e=>nomatch e)');
addRow('prev_cons_cons_eq',['α','inst','l','a','z','h'],'prevHeadPA certificate a (z::l) h',base+'(l:List α) (a z:α) (h:a∈a::z::l),'+M+'prevCF (a::z::l) a h=(z::l).getLast (fun e=>nomatch e)');
addRow("prev_cons_cons_of_ne'",['α','inst','l','a','b','z','h','h1','h2'],"prevSecond' certificate a b z l h h1 h2",p3+' a≠b → a=z → '+M+'prevCF (b::z::l) a h=b');
addRow('prev_cons_cons_of_ne',['α','inst','l','a','b','h','hne'],'prevSecond certificate a b l h hne',base+'(l:List α) (a b:α) (h:a∈b::a::l),a≠b → '+M+'prevCF (b::a::l) a h=b');
addRow('prev_ne_cons_cons',['α','inst','l','a','b','z','h','h1','h2'],'prevSkip certificate a b z l h h1 h2',p3+' ∀ h1:a≠b,a≠z → '+M+'prevCF (b::z::l) a h='+M+'prevCF (z::l) a ('+N+'memTailOfNe h h1)');

const c=saveCompactPlan('.work/fin-functions/plans-cycle-mod-exact.json',rows);
console.log('new cyclic modular PA task',id,'expanded SHA',c.expandedSHA256);