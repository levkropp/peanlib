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
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',L='Peanlib.NNRatLiftSupport.',A='Peanlib.RatAdditionBridge.',N=R+'NNQ',rows=[]
const n=v(1),d=v(0),m=mul(n,d),h=lt(0,d),h2=le(plus(m,m),0),goal=eq(n,0),np=lt(0,n),ne=not(goal),le0=le(n,0)
const posP=['mp',not(le0),['use','rp_not_le',n,0],['intro',['mp',goal,'hyp',lin([le0],goal)]]]
const mulP=['mp',h,['mp',np,['use','rp_mul_pos',n,d],'hyp'],'hyp']
const p=['dne',['intro',['have',np,posP,['have',lt(0,m),mulP,lin([h2,lt(0,m)],'bot')]]]]
const task=['pa',wrap(2,[h,h2],goal),'?'],proof=['gen',['gen',['intro',['intro',p]]]],id='nnratabs_'+sha(line(task)).slice(0,16)
const qn='('+R+'nnnum q)',qd='('+R+'nnden q)',rn='('+R+'rneg q.val)'
rows.push({name:'NNRat.abs_coe',task,proof,ast:task[1],id,ratCoreSupport:true,ratOrderSupport:true,ratLiftSupport:true,binders:['q'],args:[qn,qd,'('+R+'denPos q.val)'],normalizedType:'∀ (q : '+N+'), '+L+'rmax q.val '+rn+' = q.val',host:'by\n    unfold '+L+'rmax\n    split\n    · rename_i h\n      have hn : '+rn+'.num = Int.neg (Int.ofNat '+qn+') := congrArg Int.neg ('+R+'nnNumInt q).symm\n      have ip : '+O+'ipos '+rn+'.num=0 := by rw [hn]; cases '+qn+' <;> rfl\n      have ine : '+O+'ineg '+rn+'.num='+qn+' := by rw [hn]; cases '+qn+' <;> rfl\n      have k := ('+O+'ratLeCross q.val '+rn+').mp h\n      unfold '+O+'crossLeft '+O+'crossRight at k\n      rw ['+O+'nnPosCoord q,'+O+'nnNegCoord q,ip,ine] at k\n      change '+qn+'*'+qd+'+'+qn+'*'+qd+' ≤ 0*'+qd+'+0*'+qd+' at k\n      rw [Nat.zero_mul] at k\n      have e : q.val.num=0 := ('+R+'nnNumInt q).symm.trans (congrArg Int.ofNat (certificate k))\n      exact '+R+'ratFields ((congrArg Int.neg e).trans e.symm) rfl\n    · rfl'})
const old=json('.work/nnrat-complete/plans-operations.json').find(p=>p.name==='NNRat.coe_add'),sub=L+'nnTo ('+A+'rsub Replay.arithmetic a.val b.val)'
rows.push({...old,name:'NNRat.sub_def',ratLiftSupport:true,normalizedType:'∀ (a b : '+N+'), '+sub+'='+sub,host:'rfl'})
save('.work/nnrat-complete/plans-abs-sub.json',JSON.stringify(rows))


