import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const rows=[],g='Peanlib.SubgraphSupport.',top=(n,h)=>'(⟨0%'+n+',Nat.mod_lt 0 '+h+'⟩ : Fin '+n+').rev',zp='(Nat.pos_of_ne_zero inst.out)',Z=(n,h)=>'(⟨0%'+n+',Nat.mod_lt 0 '+h+'⟩ : Fin '+n+')'
function put(name,ast,proof,binders,args,host,normalizedType){const task=['pa',ast,'?'];rows.push({name:'Fin.'+name,task,proof,ast,id:'finnumorder_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType})}
const m=V(1),n=V(0),ce=eq(m,n),cx=imp(ce,ce),tp=top('m','(Nat.pos_of_ne_zero im.out)'),tq=top('n','(Nat.pos_of_ne_zero in_.out)')
put('cast_top',wrap(2,[],cx),['gen',['gen',['intro','hyp']]],['m','n','im','in_','h'],['m','n'],'by cases certificate h; exact Fin.eq_of_val_eq rfl','∀ {m n : Nat} [im : NeZero m] [in_ : NeZero n] (h : m=n), Fin.cast h '+tp+' = '+tq)
const t0=top('n',zp),t1=top('(n+1)','(Nat.zero_lt_succ n)'),N=V(4),z=V(3),z1=V(2),a=V(1),b=V(0),hs=[eq(z,0),eq(z1,0),eq(add(s(z),a),N),eq(add(s(z1),b),s(N))],goal=eq(s(a),b),lp=linearScript(wrap(5,hs,goal)).proof
put('succ_top',wrap(5,hs,goal),lp,['n','inst'],['n',Z('n',zp)+'.val',Z('(n+1)','(Nat.zero_lt_succ n)')+'.val','('+t0+').val','('+t1+').val','(Nat.zero_mod n)','(Nat.zero_mod (n+1))','(('+g+'subGraph n (Nat.succ '+Z('n',zp)+'.val)).1 '+Z('n',zp)+'.isLt)','(('+g+'subGraph (n+1) (Nat.succ '+Z('(n+1)','(Nat.zero_lt_succ n)')+'.val)).1 '+Z('(n+1)','(Nat.zero_lt_succ n)')+'.isLt)'],'Fin.eq_of_val_eq certificate','∀ (n : Nat) [inst : NeZero n], ('+t0+').succ = '+t1)
const x=V(0),ie=['iff',le(x,0),eq(x,0)],p1=lin(1,[le(x,0)],eq(x,0)),p2=lin(1,[eq(x,0)],le(x,0))
put("le_zero_iff'",wrap(1,[],ie),['gen',['both',['intro',p1],['intro',p2]]],['n','inst','k'],['k.val'],'Iff.intro (fun h => Fin.eq_of_val_eq ((certificate.mp ((Nat.zero_mod n) ▸ (show k.val ≤ 0%n from h))).trans (Nat.zero_mod n).symm)) (fun h => show k.val ≤ 0%n from (Nat.zero_mod n).symm ▸ certificate.mpr ((congrArg Fin.val h).trans (Nat.zero_mod n)))','∀ {n : Nat} [inst : NeZero n] {k : Fin n}, k.val ≤ 0%n ↔ k = '+Z('n',zp))
const p=not(eq(x,0)),q=lt(0,x),h=le(x,0),bad=['mp',eq(x,0),'hyp',lin(1,[h],eq(x,0))],pos=['mp',not(h),['use','rp_not_le',x,0],['intro',bad]]
put("last_pos'",wrap(1,[p],q),['gen',['intro',pos]],['n','inst'],['n','inst.out'],'(Nat.zero_mod (n+1)).symm ▸ certificate','∀ {n : Nat} [inst : NeZero n], 0%(n+1)<n')
const M=V(2),k=V(1),one=V(0),R=and(imp(eq(M,0),eq(one,1)),imp(lt(0,M),and(lt(one,M),['ex',eq(add(mul(shift(M),V(0)),shift(one)),1)])))
const hne=not(eq(k,0)),h0=le(k,0),h1=lt(0,k),p0=['mp',not(h0),['use','rp_not_le',k,0],['intro',['mp',eq(k,0),'hyp',lin(3,[h0],eq(k,0))]]],bound=le(one,1),pbound=['mp',R,['use','remainder_le',1,M,one],'hyp']
const go=le(one,k),pGoal=['have',h1,p0,['have',bound,pbound,lin(3,[h1,bound],go)]]
put('one_le_of_ne_zero',wrap(3,[hne,R],go),['gen',['gen',['gen',['intro',['intro',pGoal]]]]],['n','k','h'],['n','k.val','(1%n)','(fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod n).symm)))','('+g+'modGraph 1 n)'],'certificate','∀ {n : Nat} {k : Fin n}, k ≠ '+Z('n','(Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)')+' → 1%n ≤ k.val')
save('.work/fin-gcd6/plans-numeral-order.json',JSON.stringify(rows));console.log('planned',rows.length)

