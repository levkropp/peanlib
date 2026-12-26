import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0],cut=json('pa.json').find(e=>e[0]==='nat_le_succ_iff_eq_or_le')[1],ast=['and',p.ast,cut],task=['pa',ast,'?'];
const pp=p.proof[0]==='library'?p.proof[2]:p.proof,proof=['library',p.proof[0]==='library'?p.proof[1]:[],['both',pp,['use','nat_le_succ_iff_eq_or_le']]],id='natrange_'+sha(line(task)).slice(0,16),rows=[],P='Peanlib.NatRangeExact.';
const add=(name,binders,normalizedType,host)=>rows.push({...p,name,task,ast,proof,id,binders,normalizedType,host:P+host,normalizedOnly:true,unitShapeSupport:true,natRangeExactSupport:true});
const sub=(a,b)=>'(∀ ⦃x:Nat⦄,x∈List.range '+a+'→x∈List.range '+b+')';
for(const cls of ['Finset','Multiset']){
 add(cls+'.card_range',['n'],'∀ n:Nat,(List.range n).length=n','card certificate n');
 add(cls+'.notMem_range_self',['n'],'∀ n:Nat,n∉List.range n','notSelf certificate n');
 add(cls+'.self_mem_range_succ',['n'],'∀ n:Nat,n∈List.range (n+1)','selfSucc certificate n');
}
add('Finset.mem_range',['n','m'],'∀ {n m:Nat},m∈List.range n↔m<n','mem certificate n m');
add('Multiset.mem_range',['m','n'],'∀ {m n:Nat},m∈List.range n↔m<n','mem certificate n m');
add('Finset.range_subset_range',['n','m'],'∀ {n m:Nat},'+sub('n','m')+'↔n≤m','subset certificate n m');
add('Multiset.range_subset',['m','n'],'∀ {m n:Nat},'+sub('m','n')+'↔m≤n','subset certificate m n');
add('Finset.range_mono',['n','m','h'],'∀ ⦃n m:Nat⦄,n≤m→'+sub('n','m'),'subsetForward certificate n m h');
add('Finset.strictMono_range',['n','m','h'],'∀ ⦃n m:Nat⦄,n<m→'+sub('n','m')+'∧¬'+sub('m','n'),'strictSubset certificate n m h');
add('Finset.mem_range_succ_iff',['a','b'],'∀ {a b:Nat},a∈List.range b.succ↔a≤b','memSucc certificate a b');
add('Finset.mem_range_le',['n','x','h'],'∀ {n x:Nat},x∈List.range n→x≤n','memLe certificate n x h');
add('Finset.mem_range_sub_ne_zero',['n','x','h'],'∀ {n x:Nat},x∈List.range n→n-x≠0','subNeZero certificate n x h');
add('Finset.nonempty_range_iff',['n'],'∀ {n:Nat},(∃ x,x∈List.range n)↔n≠0','nonempty certificate n');
add('Finset.nonempty_range_add_one',['n'],'∀ {n:Nat},∃ x,x∈List.range (n+1)','nonemptySucc certificate n');
add('Finset.range_nontrivial',['n','h'],'∀ {n:Nat},1<n→∃ x,x∈List.range n∧∃ y,y∈List.range n∧x≠y','nontrivial certificate n h');
add('Multiset.nodup_range',['n'],'∀ n:Nat,(List.range n).Nodup','nodup certificate n');
save('.work/fin-functions/plans-nat-range-exact.json',pretty(rows));