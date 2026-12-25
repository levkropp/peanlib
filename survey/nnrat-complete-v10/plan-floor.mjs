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
const n=v(2),d=v(1),q=v(0),QG=and(imp(eq(d,0),eq(q,0)),imp(lt(0,d),['ex',and(lt(v(0),shift(d)),eq(plus(mul(shift(d),shift(q)),v(0)),shift(n)))])),d1=eq(d,1),qlo=le(mul(d,q),n),qhi=lt(n,mul(d,s(q))),dl=lt(0,d)
const p0=['mp',QG,['use','quotient_lower',n,d,q],'hyp'],p1=['mp',QG,['mp',dl,['use','quotient_upper',n,d,q],'hyp'],'hyp'],c0=eq(mul(d,q),mul(1,q)),c1=eq(mul(d,s(q)),mul(1,s(q))),e0=eq(mul(1,q),q),e1=eq(mul(1,s(q)),s(q))
const goal=eq(q,n),body=['have',dl,lin([d1],dl),['have',qlo,p0,['have',qhi,p1,['have',c0,['congr',mul(v(0),shift(q)),d,1,'hyp'],['have',c1,['congr',mul(v(0),shift(s(q))),d,1,'hyp'],['have',e0,'ring',['have',e1,'ring',lin([qlo,qhi,c0,c1,e0,e1],goal)]]]]]]]
const task=['pa',wrap(3,[QG,d1],goal),'?'],proof=['gen',['gen',['gen',['intro',['intro',body]]]]],id='nnratfloor_'+sha(line(task)).slice(0,16),R='Peanlib.RatCoreBridge.',N=R+'NNQ',nf=R+'nnnum',df=R+'nnden',qN='('+nf+' q)',qD='('+df+' q)',F='Rat.floor q.val',args=[qN,qD,'('+qN+'/'+qD+')','(Peanlib.SubgraphSupport.divGraph '+qN+' '+qD+')'],rows=[]
const floorProof='have calcFloor : Rat.floor q.val = Int.ofNat ('+qN+'/'+qD+') := by\n      unfold Rat.floor\n      split\n      · rename_i h\n        exact ('+R+'nnNumInt q).symm.trans (congrArg Int.ofNat (certificate h).symm)\n      · rw [← '+R+'nnNumInt q]; rfl'
for(const [name,typ,host]of [['floor_def','(Rat.floor q.val).toNat = '+qN+'/'+qD,'exact congrArg Int.toNat calcFloor'],['coe_floor','Int.ofNat (Rat.floor q.val).toNat = Rat.floor q.val','exact (congrArg Int.ofNat (congrArg Int.toNat calcFloor)).trans calcFloor.symm'],['floor_coe','(Rat.floor q.val).toNat = (Rat.floor q.val).toNat','exact (congrArg Int.toNat calcFloor).trans (congrArg Int.toNat calcFloor).symm']])
 rows.push({name:'NNRat.'+name,task,proof,ast:task[1],id,ratCoreSupport:true,binders:['q'],args,normalizedType:'∀ (q : '+N+'), '+typ,host:'by\n    '+floorProof+'\n    '+host})
save('.work/nnrat-complete/plans-floor.json',JSON.stringify(rows));console.log('planned',rows.length)

