import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-natfind.json')[0],rows=[],N='Peanlib.PNatFind.',f=N+'find p h',b='∀ {p:PNat→Prop} [inst:DecidablePred p] (h:∃ n,p n)';
function add(name,binders,host,normalizedType){rows.push({...p,name:'PNat.'+name,binders,normalizedType,host:N+host,pnatFindSupport:true,natFindSupport:true,normalizedOnly:true,rawFirst:false})}
add('find_spec',['p','inst','h'],'spec certificate p h',b+', p ('+f+')');
add('find_min',['p','inst','h','m','hm'],'min certificate p h m hm',b+' {m:PNat}, m.val<('+f+').val→¬p m');
add("find_min'",['p','inst','h','m','hm'],'minLe certificate p h m hm',b+' {m:PNat}, p m→('+f+').val≤m.val');
add('find_eq_iff',['p','inst','h','m'],'eqIff certificate p h m',b+' {m:PNat}, '+f+'=m ↔ p m ∧ ∀ n:PNat,n.val<m.val→¬p n');
add('find_lt_iff',['p','inst','h','n'],'ltIff certificate p h n',b+' (n:PNat), ('+f+').val<n.val ↔ ∃ m:PNat,m.val<n.val ∧ p m');
add('find_le_iff',['p','inst','h','n'],'leIff certificate p h n',b+' (n:PNat), ('+f+').val≤n.val ↔ ∃ m:PNat,m.val≤n.val ∧ p m');
add('le_find_iff',['p','inst','h','n'],'leFind certificate p h n',b+' (n:PNat), n.val≤('+f+').val ↔ ∀ m:PNat,m.val<n.val→¬p m');
add('lt_find_iff',['p','inst','h','n'],'ltFind certificate p h n',b+' (n:PNat), n.val<('+f+').val ↔ ∀ m:PNat,m.val≤n.val→¬p m');
add('find_eq_one',['p','inst','h'],'eqOne certificate p h',b+', '+f+'='+N+'oneCF ↔ p '+N+'oneCF');
add('one_le_find',['p','inst','h'],'oneLt certificate p h',b+', 1<('+f+').val ↔ ¬p '+N+'oneCF');
add('find_mono',['p','q','inst','inst2','h','hp','hq'],'mono certificate p q h hp hq','∀ {p q:PNat→Prop} [inst:DecidablePred p] [inst2:DecidablePred q], (∀ n,q n→p n)→∀ {hp:∃ n,p n} {hq:∃ n,q n}, ('+N+'find p hp).val≤('+N+'find q hq).val');
add('find_le',['p','inst','n','h','hn'],'minLe certificate p h n hn','∀ {p:PNat→Prop} [inst:DecidablePred p] {n:PNat} {h:∃ n,p n}, p n→('+f+').val≤n.val');
add('find_comp_succ',['p','inst','h','h2','h1'],'compSucc certificate p h h2 h1',b+' (h2:∃ n,p ('+N+'succCF n)), ¬p '+N+'oneCF+'+'→'+f+'='+N+'succCF ('+N+'find (fun n=>p ('+N+'succCF n)) h2)');
rows[rows.length-1].normalizedType=rows[rows.length-1].normalizedType.replace('oneCF+→','oneCF→');
save('.work/fin-functions/plans-pnatfind.json',pretty(rows));
