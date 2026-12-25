import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),atom=a=>Array.isArray(a)&&['=','lt','le'].includes(a[0]),wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
const binder=x=>Array.isArray(x)&&["all","ex"].includes(x[0]); const linearRel=atom;
function shift(t,d=1,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return ['v',t[1]>=depth?t[1]+d:t[1]]
 if(binder(t))return [t[0],shift(t[1],d,depth+1)]
 return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]
}
function instantiate(t,w,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return t[1]===depth?shift(w,depth):['v',t[1]>depth?t[1]-1:t[1]]
 if(binder(t))return [t[0],instantiate(t[1],w,depth+1)]
 return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]
}
const mul=(a,b)=>['*',a,b],v=i=>['v',i]
function lin(hs,g){
 const used=new Map()
 function atomize(t){if(!Array.isArray(t))return t;if(t[0]==='v'||t[0]==='*'){let k=JSON.stringify(t);if(!used.has(k))used.set(k,{term:t,i:used.size});return v(used.get(k).i)}return [t[0],...t.slice(1).map(atomize)]}
 const h=hs.map(atomize),goal=atomize(g),ts=[...used.values()];let f=wrap(ts.length,h,goal),d=linearScript(f).proof
 if(!d)throw Error('linear failure '+JSON.stringify([hs,g]))
 for(const x of ts.reverse()){let b=f[1];d=['spec',b,x.term,d];f=instantiate(b,x.term)}
 for(const h of hs){if(!same(f[1],h))throw Error('wrong premise');d=['mp',h,d,'hyp'];f=f[2]}
 if(!same(f,g))throw Error('wrong goal')
 return d
}
const n=v(8),a=v(7),b=v(6),s0=v(5),ar=v(4),q=v(3),r=v(2),rr=v(1),z=v(0)
const R=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(plus(mul(shift(m),v(0)),shift(r)),shift(x))])))
const h1=eq(plus(plus(a,ar),1),n),h2=eq(plus(b,s0),n),h3=eq(plus(plus(r,rr),1),n),h4=lt(rr,n),g=eq(z,rr),GS='Peanlib.SubgraphSupport.',rows=[]
function make(name,sub){
 const x=sub?plus(s0,a):plus(a,b),y=sub?plus(ar,b):plus(s0,ar)
 const split=eq(plus(mul(n,q),r),x),rg=R(y,n,z),alt=R(rr,n,rr)
 const hs=[h1,h2,h3,h4,split,rg],Qeq=eq(plus(y,mul(n,q)),plus(rr,n))
 const ModEq=['ex',['ex',eq(plus(shift(y,2),mul(shift(n,2),v(1))),plus(shift(rr,2),mul(shift(n,2),v(0))))]]
 const modProof=['have',Qeq,lin([h1,h2,h3,split],Qeq),['witness',q,['witness',1,['trans',plus(rr,n),'hyp','ring']]]]
 const altProof=['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]]
 const forward=['left',imp(g,ModEq),['mp',alt,['mp',rg,['use','mod_eq_iff_remainders',n,y,rr,z,rr],'hyp'],'hyp']]
 let proof=['have',alt,altProof,['mp',ModEq,forward,modProof]]
 for(const _ of hs)proof=['intro',proof];for(let i=0;i<9;i++)proof=['gen',proof]
 const task=['pa',wrap(9,hs,g),'?'],id='revmod_'+sha(line(task)).slice(0,16)
 const xL=sub?'(n-b.val+a.val)':'(a.val+b.val)',yL=sub?'(a.rev.val+b.val)':'(n-b.val+a.rev.val)',input=sub?'(a-b)':'(a+b)',output=sub?'(a.rev+b)':'(a.rev-b)'
 const pos='(Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)'
 const revGraph=(v,vr)=>'(by have h := ('+GS+'subGraph n (Nat.succ '+v+'.val)).1 '+v+'.isLt; exact (Nat.add_assoc '+v+'.val '+vr+'.val 1).trans ((congrArg ('+v+'.val + ·) (Nat.add_comm '+vr+'.val 1)).trans ((Nat.add_assoc '+v+'.val 1 '+vr+'.val).symm.trans h)))'
 rows.push({name:'Fin.'+name,task,proof,ast:task[1],id,binders:['n','a','b'],args:['n','a.val','b.val','(n-b.val)','a.rev.val','('+xL+'/n)',input+'.val',input+'.rev.val',output+'.val',revGraph('a','a.rev'),' (('+GS+'subGraph n b.val).1 (Nat.le_of_lt b.isLt))',revGraph(input,input+'.rev'),input+'.rev.isLt','('+GS+'splitNat '+pos+' '+xL+')','('+GS+'modGraph '+yL+' n)'],host:'Fin.eq_of_val_eq certificate.symm'})
}
make('rev_add',false);make('rev_sub',true)
save('.work/fin-gcd6/plans-revmod.json',JSON.stringify(rows));console.log('planned',rows.length)

