import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],GUnused=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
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
const g=v(1),p=v(0),gp=lt(0,g),pe=eq(p,0),pp=lt(0,p),ple=le(p,0),mp=lt(0,mul(g,p)),me=eq(mul(g,p),0),f=wrap(2,[gp,me],pe)
const pos=['mp',not(ple),['use','rp_not_le',p,0],['intro',['mp',pe,'hyp',lin([ple],pe)]]]
const mulpos=['mp',pp,['mp',gp,['use','rp_mul_pos',g,p],'hyp'],'hyp']
const pr=['gen',['gen',['intro',['intro',['dne',['intro',['have',pp,pos,['have',mp,mulpos,lin([me,mp],'bot')]]]]]]]]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_div'),lift=json('.work/nnrat-complete/plans-lift.json')[0],R='Peanlib.RatCoreBridge.',P='Peanlib.RatProductBridge.',L='Peanlib.NNRatLiftSupport.',S='Peanlib.RatToNNMulSupport.',full=old.proof,task=['pa',and(old.task[1],and(lift.task[1],f)),'?'],proof=['library',full[1],['both',full[2],['both',lift.proof,pr]]]
const row={...old,name:'Rat.toNNRat_mul',task,proof,ast:task[1],id:'ratnnmul_'+sha(line(task)).slice(0,16),ratLiftSupport:true,ratAddSupport:true,ratSubSupport:true,ratToNNMul:true,binders:['p','q','hp'],args:[],normalizedType:'\u2200 {p q : Rat}, '+R+'rle '+R+'rzero p \u2192 '+L+'nnTo ('+P+'rmul Replay.arithmetic.1 p q)='+P+'nnmul Replay.arithmetic.1 ('+L+'nnTo p) ('+L+'nnTo q)',host:S+'liftMul certificate.1 certificate.2.1 certificate.2.2 p q hp'}
save('.work/nnrat-complete/plans-signed-lift-mul.json',JSON.stringify([row]))