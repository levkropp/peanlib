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
const l=v(4),r=v(3),L=v(2),R=v(1),g=v(0),lg=mul(l,g),rg=mul(r,g),gp=lt(0,g),hL=eq(lg,L),hR=eq(rg,R),lr=le(l,r),LR=le(L,R),RL=lt(R,L),rl=lt(r,l),scaled=lt(rg,lg)
const forward=['intro',['mp',['not',RL],['use','rp_not_lt',R,L],['intro',['have',scaled,lin([hL,hR,RL],scaled),['have',rl,['mp',scaled,['use','rp_mul_lt_cancel',r,l,g],'hyp'],lin([lr,rl],'bot')]]]]]
const strict=['mp',le(g,g),['mp',gp,['mp',rl,['use','rp_mul_lt_mul',r,l,g,g],'hyp'],'hyp'],['use','le_refl',g]]
const backward=['intro',['mp',['not',rl],['use','rp_not_lt',r,l],['intro',['have',scaled,strict,['have',RL,lin([hL,hR,scaled],RL),lin([LR,RL],'bot')]]]]]
const hs=[gp,hL,hR],f=wrap(5,hs,iff(lr,LR));let p=['both',forward,backward];for(const _ of hs)p=['intro',p];for(let i=0;i<5;i++)p=['gen',p]
const task=['pa',f,'?'],CR='Peanlib.RatCoreBridge.',S='Peanlib.RatSignedNormalizeBridge.',C='Peanlib.NNRatSignedCrossSupport.',O='Peanlib.RatOrderBridge.'
const rows=[{name:'Rat.divInt_le_divInt',task,proof:p,ast:f,id:'ratcrossle_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratNormSupport:true,ratProductSupport:true,ratSignedCross:true,binders:['a','b','c','d','hb','hd'],args:[],normalizedType:'\u2200 {a b c d : Int}, Int.lt 0 b \u2192 Int.lt 0 d \u2192 ('+CR+'rle ('+S+'divSigned a b) ('+S+'divSigned c d) \u2194 Int.le (Int.mul a d) (Int.mul c b))',host:'by\n    cases b with\n    | ofNat b =>\n      cases d with\n      | ofNat d => exact '+C+'normCrossLe certificate a c b d ('+C+'intPosNat b hb) ('+C+'intPosNat d hd)\n      | negSucc n => exact False.elim ('+O+'intNegNotPositive n hd)\n    | negSucc n => exact False.elim ('+O+'intNegNotPositive n hb)'}]
save('.work/nnrat-complete/plans-signed-cross.json',JSON.stringify(rows))