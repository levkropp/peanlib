import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){hs=hs.filter(linearRel);if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(5),i=V(4),r=V(3),u=V(2),z=V(1),w=V(0),N=s(n),x=add(u,i)
const R=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(add(mul(shift(m),V(0)),shift(r)),shift(x))])))
const A=R(1,N,r),B=R(x,N,z),S=and(imp(le(1,i),eq(add(1,w),i)),imp(le(i,1),eq(w,0)))
const h1=lt(i,N),h2=lt(r,N),h3=lt(z,N),h4=eq(add(r,u),N),hs=[h1,h2,h3,h4,A,B,S]
const iz=eq(i,0),nz=not(iz),np=lt(0,n),nn=not(np),bound1=lt(1,N),r1=eq(r,1),e0=eq(z,n),e1=eq(z,w),goal=and(imp(iz,e0),imp(nz,e1))
const alt=R(1,N,1)
const rProof=['have',bound1,lin(6,[np],bound1),['have',alt,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',alt,['mp',A,['use','remainder_unique',1,N,r,1],'hyp'],'hyp']]]
const small=R(x,N,x),xlt=lt(x,N),xx=eq(z,x)
const smallR=['have',xlt,lin(6,[r1,h4,iz],xlt),['have',small,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',small,['mp',B,['use','remainder_unique',x,N,z,x],'hyp'],'hyp']]]
const y0=['have',r1,rProof,['have',xx,smallR,lin(6,[r1,h4,iz,xx],e0)]]
const no0=['have',le(n,0),['mp',nn,['use','rp_not_lt',0,n],'hyp'],lin(6,[le(n,0),h3],e0)]
const first=['intro',['dne',['intro',['mp',nn,['intro',['mp',e0,'hyp',no0]],['intro',['mp',e0,'hyp',y0]]]]]]
const ip=lt(0,i),notip=not(ip),ile=le(i,0)
const ipP=['mp',not(ile),['use','rp_not_le',i,0],['intro',['mp',iz,'hyp',lin(6,[ile],iz)]]]
const oneLe=le(1,i),we=eq(add(1,w),i),qEq=eq(add(N,w),x),wb=lt(w,N),alt2=R(x,N,w)
const remP=['both',['intro',lin(6,[qEq,eq(N,0)],eq(w,x))],['intro',['both','hyp',['witness',1,['trans',add(N,w),'ring','hyp']]]]]
const second=['intro',['have',ip,ipP,['have',np,lin(6,[ip,h1],np),['have',r1,rProof,['have',oneLe,lin(6,[ip],oneLe),['have',we,['mp',oneLe,['left',S[2],'hyp'],'hyp'],['have',qEq,lin(6,[r1,h4,we],qEq),['have',wb,lin(6,[h1,we],wb),['have',alt2,remP,['mp',alt2,['mp',B,['use','remainder_unique',x,N,z,w],'hyp'],'hyp']]]]]]]]]]
let proof=['both',first,second];for(const _ of hs)proof=['intro',proof];for(let i=0;i<6;i++)proof=['gen',proof]
const task=['pa',wrap(6,hs,goal),'?'],G='Peanlib.SubgraphSupport.',zL='((n+1-1%(n+1)+a.val)%(n+1))',Z='(⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))'
const row={name:'Fin.coe_sub_one',task,proof,ast:task[1],id:'suboneite_'+sha(line(task)).slice(0,16),binders:['n','a'],args:['n','a.val','(1%(n+1))','(n+1-1%(n+1))',zL,'(a.val-1)','a.isLt','(Nat.mod_lt 1 (Nat.zero_lt_succ n))','(Nat.mod_lt _ (Nat.zero_lt_succ n))','(('+G+'subGraph (n+1) (1%(n+1))).1 (Nat.le_of_lt (Nat.mod_lt 1 (Nat.zero_lt_succ n))))','('+G+'modGraph 1 (n+1))','('+G+'modGraph (n+1-1%(n+1)+a.val) (n+1))','('+G+'subGraph a.val 1)'],host:'by\n    split\n    · rename_i h; exact certificate.1 ((congrArg Fin.val h).trans (Nat.zero_mod (n+1)))\n    · rename_i h; exact certificate.2 (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm)))',normalizedType:'∀ {n : Nat} (a : Fin (n+1)), '+zL+' = if a='+Z+' then n else a.val-1'}
save('.work/fin-gcd6/plans-subone-ite.json',JSON.stringify([row]));console.log('planned')
