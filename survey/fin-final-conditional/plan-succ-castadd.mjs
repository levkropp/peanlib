import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(2),i=V(1),z=V(0),h=eq(z,0),e=eq(s(i),n),g=and(imp(e,eq(s(i),add(n,z))),imp(not(e),eq(s(i),s(i))))
const task=['pa',wrap(3,[h],g),'?'],proof=['gen',['gen',['gen',['intro',['both',['intro',lin(3,[h,e],eq(s(i),add(n,z)))],['intro','ring']]]]]]
const zero='(⟨0%(m+1),Nat.mod_lt 0 (Nat.zero_lt_succ m)⟩ : Fin (m+1))',right='(⟨n+0%(m+1),Nat.add_lt_add_left (Nat.mod_lt 0 (Nat.zero_lt_succ m)) n⟩ : Fin (n+m+1))',left='(⟨i.val+1,Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) (fun e => h (Fin.eq_of_val_eq e))) (Nat.le_add_right n (m+1))⟩ : Fin (n+m+1))'
const row={name:'Fin.succ_castAdd',task,proof,ast:task[1],id:'succcastadd_'+sha(line(task)).slice(0,16),binders:['n','m','i'],args:['n','i.val','(0%(m+1))','(Nat.zero_mod (m+1))'],host:'by\n    split\n    · rename_i h; exact Fin.eq_of_val_eq (certificate.1 (congrArg Fin.val h))\n    · rename_i h; exact Fin.eq_of_val_eq (certificate.2 (fun e => h (Fin.eq_of_val_eq e)))',normalizedType:'∀ {n m : Nat} (i : Fin n), (Fin.castAdd m i).succ = if h : i.succ=Fin.last n then '+right+' else '+left}
save('.work/fin-gcd6/plans-succ-castadd.json',JSON.stringify([row]))
