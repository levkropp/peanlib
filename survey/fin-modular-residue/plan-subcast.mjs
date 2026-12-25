import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){hs=hs.filter(linearRel);if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const m=V(8),n=V(7),a=V(6),b=V(5),u=V(4),v=V(3),w=V(2),r=V(1),t=V(0)
const R=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(add(mul(shift(m),V(0)),shift(r)),shift(x))])))
const S=(x,y,z)=>and(imp(le(y,x),eq(add(y,z),x)),imp(le(x,y),eq(z,0)))
const rm=R(add(u,a),m,r),rn=R(add(v,a),n,t),hm=eq(add(b,u),m),hn=eq(add(b,v),n)
const bm=lt(a,m),bn=lt(a,n),hw=eq(add(b,w),a),base=[bm,bn,hm,hn,rm,rn],h1=[...base,hw]
function deriveR(x,m,r,w,graph,eqw,bound,q){
 const alt=R(x,m,w),er=eq(r,w),pair=q?['trans',add(m,w),'ring','hyp']:'ring'
 const zero=lin(9,[eqw,eq(m,0)],eq(w,x))
 const p=['both',['intro',zero],['intro',['both','hyp',['witness',q,pair]]]]
 return {er,proof:['have',bound,lin(9,[...h1],bound),['have',eqw,lin(9,[...h1],eqw),['have',alt,p,['mp',alt,['mp',graph,['use','remainder_unique',x,m,r,w],'hyp'],'hyp']]]]}
}
const mr=deriveR(add(u,a),m,r,w,rm,eq(add(m,w),add(u,a)),lt(w,m),1)
const nr=deriveR(add(v,a),n,t,w,rn,eq(add(n,w),add(v,a)),lt(w,n),1)
const go=eq(t,r),p=['have',mr.er,mr.proof,['have',nr.er,nr.proof,lin(9,[mr.er,nr.er],go)]]
let proof=p;for(const _ of h1)proof=['intro',proof];for(let i=0;i<9;i++)proof=['gen',proof]
const task=['pa',wrap(9,h1,go),'?'],rows=[],G='Peanlib.SubgraphSupport.',sub=(m,b,pr)=>'(('+G+'subGraph '+m+' '+b+').1 '+pr+')'
const common=['m','n','a.val','b.val','(m-b.val)','(n-b.val)']
const rargs=['((m-b.val+a.val)%m)','((n-b.val+a.val)%n)'],rgraphs=['('+G+'modGraph (m-b.val+a.val) m)','('+G+'modGraph (n-b.val+a.val) n)']
rows.push({name:'Fin.val_sub_castLT_of_le',binders:['n','m','a','b','ha','h'],args:[...common,'(a.val-b.val)',...rargs,'a.isLt','ha',sub('m','b.val','(Nat.le_of_lt b.isLt)'),sub('n','b.val','(Nat.le_trans h (Nat.le_of_lt ha))'),...rgraphs,sub('a.val','b.val','h')],host:'certificate',normalizedType:'∀ {n m : Nat} {a b : Fin m}, a.val < n → b.val ≤ a.val → (n-b.val+a.val)%n = (m-b.val+a.val)%m',task,proof,ast:task[1],id:'finsubcast_'+sha(line(task)).slice(0,16)})
const blt=lt(a,b),bm2=lt(b,m),bn2=lt(b,n),h2=[blt,bm2,bn2,hm,hn,rm,rn,S(add(r,n),m,w)]
function small(x,m,r,graph,base,eqn){
 const alt=R(x,m,x),bnd=lt(x,m)
 return ['have',bnd,lin(9,[blt,eqn],bnd),['have',alt,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',alt,['mp',graph,['use','remainder_unique',x,m,r,x],'hyp'],'hyp']]]
}
const e1=eq(r,add(u,a)),e2=eq(t,add(v,a)),lower=le(m,add(r,n)),diff=eq(add(m,w),add(r,n)),target=eq(t,w)
const pr=['have',e1,small(add(u,a),m,r,rm,h2,hm),['have',e2,small(add(v,a),n,t,rn,h2,hn),['have',lower,lin(9,[e1,hm,hn],lower),['have',diff,['mp',lower,['left',h2.at(-1)[2],'hyp'],'hyp'],lin(9,[e1,e2,hm,hn,diff],target)]]]]
let p2=pr;for(const _ of h2)p2=['intro',p2];for(let i=0;i<9;i++)p2=['gen',p2]
const task2=['pa',wrap(9,h2,target),'?']
rows.push({name:'Fin.val_sub_castLT_of_lt',binders:['n','m','a','b','hb','h'],args:[...common,'(((m-b.val+a.val)%m+n)-m)',...rargs,'h','b.isLt','hb',sub('m','b.val','(Nat.le_of_lt b.isLt)'),sub('n','b.val','(Nat.le_of_lt hb)'),...rgraphs,'('+G+'subGraph (((m-b.val+a.val)%m)+n) m)'],host:'certificate',normalizedType:'∀ {n m : Nat} {a b : Fin m}, b.val<n → a.val<b.val → (n-b.val+a.val)%n = (m-b.val+a.val)%m+n-m',task:task2,proof:p2,ast:task2[1],id:'finsubcast_'+sha(line(task2)).slice(0,16)})
save('.work/fin-gcd6/plans-subcast.json',JSON.stringify(rows));console.log('planned',rows.length)


