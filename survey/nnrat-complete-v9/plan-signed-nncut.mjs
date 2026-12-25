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
const ap=v(5),an=v(4),ad=v(3),bp=v(2),bn=v(1),bd=v(0),pa=le(ap,an),pb=le(bn,bp),pbS=lt(bn,bp),adP=lt(0,ad),bdP=lt(0,bd),La=plus(mul(ap,bd),mul(bn,ad)),Ra=plus(mul(an,bd),mul(bp,ad)),left=le(mul(ap,bd),mul(an,bd)),right=le(mul(bn,ad),mul(bp,ad)),rightS=lt(mul(bn,ad),mul(bp,ad)),lo=le(La,Ra),strict=lt(La,Ra)
const leftP=['mp',le(bd,bd),['mp',pa,['use','mul_le_mul',ap,an,bd,bd],'hyp'],['use','le_refl',bd]],rightP=['mp',le(ad,ad),['mp',pb,['use','mul_le_mul',bn,bp,ad,ad],'hyp'],['use','le_refl',ad]],rightSP=['mp',le(ad,ad),['mp',adP,['mp',pbS,['use','rp_mul_lt_mul',bn,bp,ad,ad],'hyp'],'hyp'],['use','le_refl',ad]]
const goal=and(imp(pa,imp(pb,lo)),imp(pa,imp(pbS,strict))),p1=['intro',['intro',['have',left,leftP,['have',right,rightP,lin([left,right],lo)]]]],p2=['intro',['intro',['have',left,leftP,['have',rightS,rightSP,lin([left,rightS],strict)]]]],f=wrap(6,[adP,bdP],goal)
let proof=['both',p1,p2];for(let i=0;i<2;i++)proof=['intro',proof];for(let i=0;i<6;i++)proof=['gen',proof]
const task=['pa',f,'?'],R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',L='Peanlib.NNRatLiftSupport.',C='Peanlib.RatToNNCutSupport.',N=R+'NNQ',rows=[]
function add(name,binders,ty,host){rows.push({name:'Rat.'+name,task,proof,ast:f,id:'ratnncut_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratNormSupport:true,ratLiftSupport:true,ratToNNCut:true,binders,args:[],normalizedType:ty,host})}
add('toNNRat_le_iff_le_coe',['q','p'],'\u2200 {q : Rat} {p : '+N+'}, '+O+'nnle ('+L+'nnTo q) p \u2194 '+R+'rle q p.val',C+'toLe certificate q p')
add("le_toNNRat_iff_coe_le'",['p','q','h'],'\u2200 {p : Rat} {q : '+N+'}, '+O+'nnlt '+R+'nnzero q \u2192 ('+O+'nnle q ('+L+'nnTo p) \u2194 '+R+'rle q.val p)',C+'leToPos certificate p q h')
add('lt_toNNRat_iff_coe_lt',['p','q'],'\u2200 {p : Rat} {q : '+N+'}, '+O+'nnlt q ('+L+'nnTo p) \u2194 '+R+'rlt q.val p',C+'ltTo certificate p q')
add('toNNRat_lt_toNNRat_iff',['p','q','h'],'\u2200 {p q : Rat}, '+R+'rlt '+R+'rzero p \u2192 ('+O+'nnlt ('+L+'nnTo q) ('+L+'nnTo p) \u2194 '+R+'rlt q p)',C+'toLtToPos certificate p q h')
add("toNNRat_lt_toNNRat_iff'",['p','q'],'\u2200 {p q : Rat}, '+O+'nnlt ('+L+'nnTo q) ('+L+'nnTo p) \u2194 '+R+'rlt q p \u2227 '+R+'rlt '+R+'rzero p',C+'toLtTo certificate p q')
add('toNNRat_lt_toNNRat_iff_of_nonneg',['p','q','h'],'\u2200 {p q : Rat}, '+R+'rle '+R+'rzero q \u2192 ('+O+'nnlt ('+L+'nnTo q) ('+L+'nnTo p) \u2194 '+R+'rlt q p)',C+'toLtToNonneg certificate p q h')
save('.work/nnrat-complete/plans-signed-nncut.json',JSON.stringify(rows))