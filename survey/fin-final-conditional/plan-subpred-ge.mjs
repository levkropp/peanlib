import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){hs=hs.filter(linearRel);if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const old=json('.work/fin-gcd6/plans-subcast.json').find(p=>p.name==='Fin.val_sub_castLT_of_lt')
const m=V(8),n=V(7),a=V(6),b=V(5),u=V(4),v=V(3),w=V(2),r=V(1),t=V(0)
let f=old.task[1],proof=old.proof;for(let i=0;i<9;i++){f=f[1];proof=proof[1]}
const oldHs=[];while(f[0]==='imp'){oldHs.push(f[1]);f=f[2];proof=proof[1]}
const [blt,bm,bn,hm,hn,rm,rn,S]=oldHs,goal=f,leAB=le(a,b),hmn=eq(m,s(n)),haeq=eq(a,b),notlt=not(blt),ble=le(b,a)
const R=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(add(mul(shift(m),V(0)),shift(r)),shift(x))])))
function zeroRem(x,m,r,graph,h){
 const he=eq(x,m),alt=R(x,m,0),result=eq(r,0)
 const altP=['both',['intro',lin(9,[he,eq(m,0)],eq(0,x))],['intro',['both','hyp',['witness',1,['trans',m,'ring',['symm','hyp']]]]]]
 return {result,proof:['have',he,lin(9,[h,haeq],he),['have',alt,altP,['mp',alt,['mp',graph,['use','remainder_unique',x,m,r,0],'hyp'],'hyp']]]}
}
const rm0=zeroRem(add(u,a),m,r,rm,hm),rn0=zeroRem(add(v,a),n,t,rn,hn),last=le(add(r,n),m),w0=eq(w,0)
const eqCase=['have',ble,['mp',notlt,['use','rp_not_lt',a,b],'hyp'],['have',haeq,lin(9,[leAB,ble],haeq),['have',rm0.result,rm0.proof,['have',rn0.result,rn0.proof,['have',last,lin(9,[rm0.result,hmn],last),['have',w0,['mp',last,['right',S[1],'hyp'],'hyp'],lin(9,[rn0.result,w0],goal)]]]]]]
let p=['dne',['intro',['mp',notlt,['intro',['mp',goal,'hyp',eqCase]],['intro',['mp',goal,'hyp',proof]]]]]
const hs=[leAB,hmn,...oldHs.slice(1)]
for(const _ of hs)p=['intro',p];for(let i=0;i<9;i++)p=['gen',p]
const task=['pa',wrap(9,hs,goal),'?'],hb='(Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun e => hb (Fin.eq_of_val_eq e)))'
const args=old.args.map((s,i)=>i===0?'(n+1)':i===1?'n':s.replace(/\bm\b/g,'(n+1)').replace(/\bhb\b/g,hb))
args.splice(10,0,'rfl')
const row={...old,name:'Fin.val_sub_castPred_of_ge',binders:['n','a','b','hb','h'],args,host:'by\n    let r := ((n+1)-b.val+a.val)%(n+1)\n    have H (k : Nat) : r+k-(1+k)=r-1 := by\n      induction k with\n      | zero => rfl\n      | succ k ih => exact (Nat.succ_sub_succ_eq_sub (r+k) (1+k)).trans ih\n    exact certificate.trans ((congrArg (fun d => r+n-d) (Nat.add_comm n 1)).trans (H n))',normalizedType:'∀ {n : Nat} {a b : Fin (n+1)} (hb : b ≠ Fin.last n) (h : a.val≤b.val), (n-b.val+a.val)%n = ((n+1)-b.val+a.val)%(n+1)-1',task,proof:p,ast:task[1],id:'subpredge_'+sha(line(task)).slice(0,16)}
save('.work/fin-gcd6/plans-subpred-ge.json',JSON.stringify([row]));console.log('planned')

