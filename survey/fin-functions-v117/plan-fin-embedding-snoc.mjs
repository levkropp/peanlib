import {json} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleInsert.',T='∀ {α:Type u} {n:Nat} {x:Fin n ↪ α} {a:α} {ha:¬∃ i:Fin n,x.toFun i=a}';
function addRow(name,binders,host,normalizedType){rows.push({...p,name,binders,host:host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,tupleIndexSupport:true,tupleInsertSupport:true,tupleConsSupport:true,tuplePartitionSupport:true})}
addRow('Fin.Embedding.snoc_castSucc',['α','n','x','a','ha','i'],'@Peanlib.FinTupleInsert.snocCastSucc certificate n (fun _=>α) x.toFun a i',T+' {i:Fin n}, @Fin.snoc n (fun _=>α) x.toFun a i.castSucc=x.toFun i');
addRow('Fin.Embedding.snoc_last',['α','n','x','a','ha'],'@Peanlib.FinTupleInsert.snocLast certificate n (fun _=>α) x.toFun a',T+', @Fin.snoc n (fun _=>α) x.toFun a (Fin.last n)=a');
const Q='Peanlib.FinTuplePartitions.';
function raw(name,binders,host){rows.push({...p,name,binders,host,normalizedType:null,normalizedOnly:false,rawFirst:true,polymorphic:false,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true})}
raw('Fin.eq_castSucc_of_ne_last',['n','x','h'],`(${Q}lastPartition certificate x).elim (fun e=>False.elim (h e)) id`);
raw('Fin.eq_castSucc_or_eq_last',['n','i'],`(${Q}lastPartition certificate i).elim Or.inr (fun h=>let ⟨j,e⟩:=h;Or.inl ⟨j,e.symm⟩)`);
raw("Fin.forall_fin_succ'",['n','P'],`(${Q}forallLast certificate P).trans ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩`);
raw("Fin.exists_fin_succ'",['n','P'],`(${Q}existsLast certificate P).trans ⟨fun h=>h.elim Or.inr Or.inl,fun h=>h.elim Or.inr Or.inl⟩`);
const keys=[...new Set(rows.flatMap(r=>Object.keys(r)))];const aligned=rows.map(r=>Object.fromEntries(keys.map(k=>[k,r[k]??null])));const compact=saveCompactPlan('.work/fin-functions/plans-fin-embedding-snoc.json',aligned);console.log(p.id,compact.expandedSHA256,rows.length);