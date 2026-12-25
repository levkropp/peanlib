import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(4),a=V(3),b=V(2),z=V(1),w=V(0),sum=add(a,b),sg=and(imp(le(n,sum),eq(add(n,w),sum)),imp(le(sum,n),eq(w,0)))
const rem=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(add(mul(shift(m),V(0)),shift(r)),shift(x))])))
const rg=rem(sum,n,z),small=lt(sum,n),large=le(n,sum)
const goal=and(imp(large,eq(z,w)),imp(small,eq(z,sum))),hs=[lt(a,n),lt(b,n),rg,sg]
const H=eq(add(n,w),sum),bound=lt(w,n),alt=rem(sum,n,w)
const mkAlt=['both',['intro',lin(5,[H,eq(n,0)],eq(w,sum))],['intro',['both',lin(5,[H,lt(a,n),lt(b,n)],bound),['witness',1,['trans',add(n,w),'ring','hyp']]]]]
const largePr=['intro',['have',H,['mp',large,['left',sg[2],'hyp'],'hyp'],['have',alt,mkAlt,['mp',alt,['mp',rg,['use','remainder_unique',sum,n,z,w],'hyp'],'hyp']]]]
const alt2=rem(sum,n,sum),smallPr=['intro',['have',alt2,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',alt2,['mp',rg,['use','remainder_unique',sum,n,z,sum],'hyp'],'hyp']]]
let proof=['both',largePr,smallPr];for(const _ of hs)proof=['intro',proof];for(let i=0;i<5;i++)proof=['gen',proof]
const task=['pa',wrap(5,hs,goal),'?'],G='Peanlib.SubgraphSupport.'
const row={name:'Fin.val_add_eq_ite',task,proof,ast:task[1],id:'finaddite_'+sha(line(task)).slice(0,16),binders:['n','a','b'],args:['n','a.val','b.val','(a.val+b.val)%n','((a.val+b.val)-n)','a.isLt','b.isLt','('+G+'modGraph (a.val+b.val) n)','('+G+'subGraph (a.val+b.val) n)'].map((s,i)=>i===3?'('+s+')':s),host:'by\n    split\n    · rename_i h; exact certificate.1 h\n    · rename_i h; exact certificate.2 (Nat.lt_of_not_ge h)',normalizedType:'∀ {n : Nat} (a b : Fin n), (a.val+b.val)%n = if n ≤ a.val+b.val then a.val+b.val-n else a.val+b.val'}
save('.work/fin-gcd6/plans-addite.json',JSON.stringify([row]));console.log('planned',JSON.stringify(proof).length)

