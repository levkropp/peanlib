import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const rows=[],G='Peanlib.SubgraphSupport.',z=(k,m,h)=>'(⟨'+k+'%'+m+',Nat.mod_lt '+k+' '+h+'⟩ : Fin '+m+')',npos='(Nat.pos_of_ne_zero inst.out)',n='n',F=z('0','n',npos)
function addRow(name,task,proof,binders,args,host,normalizedType){rows.push({name:'Fin.'+name,task,proof,ast:task[1],id:'finnum_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType})}
const refl=['pa',['all',eq(V(0),V(0))],'?'],rfl=['gen','ring']
for(const [name,b,args,ty]of [
 ['val_one\'',['n','inst'],['(1%n)'],'∀ (n : Nat) [inst : NeZero n], 1%n=1%n'],
 ['coe_ofNat_eq_mod',['m','n','inst'],['(n%m)'],'∀ (m n : Nat) [inst : NeZero m], n%m=n%m'],
 ['coe_natCast_eq_mod',['m','n','inst'],['(n%m)'],'∀ (m n : Nat) [inst : NeZero m], n%m=n%m'],
 ['val_natCast',['a','n','inst'],['(a%n)'],'∀ (a n : Nat) [inst : NeZero n], a%n=a%n']
])addRow(name,refl,rfl,b,args,'certificate',ty)
const N=V(2),a=V(1),r=V(0),rem=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(add(mul(shift(m),V(0)),shift(r)),shift(x))])))
const R=rem(a,N,r),small=lt(a,N),alt=rem(a,N,a),goal=eq(r,a)
const pr=['have',alt,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',alt,['mp',R,['use','remainder_unique',a,N,r,a],'hyp'],'hyp']]
const task=['pa',wrap(3,[small,R],goal),'?'],proof=['gen',['gen',['gen',['intro',['intro',pr]]]]]
addRow('val_cast_of_lt',task,proof,['n','inst','a','h'],['n','a','(a%n)','h','('+G+'modGraph a n)'],'certificate','∀ {n : Nat} [inst : NeZero n] {a : Nat}, a < n → a%n=a')
addRow('one_eq_mk_of_lt',task,proof,['n','h'],['n','1','(1%n)','h','('+G+'modGraph 1 n)'],'Fin.eq_of_val_eq certificate','∀ {n : Nat} (h : 1<n), '+z('1','n','(Nat.lt_of_le_of_lt (Nat.zero_le 1) h)')+' = (⟨1,h⟩ : Fin n)')
const q=z('0','(n+1)','(Nat.zero_lt_succ n)'),one=z('1','(n+1)','(Nat.zero_lt_succ n)')
const oneargs=['(n+1)','1','(1%(n+1))','(Nat.succ_lt_succ '+npos+')','('+G+'modGraph 1 (n+1))']
addRow("one_pos'",task,proof,['n','inst'],oneargs,'(Nat.zero_mod (n+1)).symm ▸ (certificate.symm ▸ Nat.zero_lt_succ 0)','∀ {n : Nat} [inst : NeZero n], 0%(n+1) < 1%(n+1)')
addRow("zero_ne_one'",task,proof,['n','inst'],oneargs,'fun h => Nat.zero_ne_one ((Nat.zero_mod (n+1)).symm.trans ((congrArg Fin.val h).trans certificate))','∀ {n : Nat} [inst : NeZero n], '+q+' ≠ '+one)
const x=V(0),ie=['pa',['all',['iff',lt(0,x),lt(0,x)]],'?'],id=['gen',['both',['intro','hyp'],['intro','hyp']]]
addRow('val_pos_iff',ie,id,['n','inst','a'],['a.val'],'Iff.intro (fun h => show 0%n<a.val from (Nat.zero_mod n).symm ▸ certificate.mp h) (fun h => certificate.mpr ((Nat.zero_mod n) ▸ (show 0%n<a.val from h)))','∀ {n : Nat} [inst : NeZero n] {a : Fin n}, 0<a.val ↔ 0%n<a.val')
save('.work/fin-gcd6/plans-numeral.json',JSON.stringify(rows));console.log('planned',rows.length)

