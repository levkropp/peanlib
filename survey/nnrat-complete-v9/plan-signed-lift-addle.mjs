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
const [ap,an,ad,bp,bn,bd,cp,cn,cd,dp,dn,dd]=Array.from({length:12},(_,i)=>v(11-i)),La=plus(mul(ap,cd),mul(cn,ad)),Ra=plus(mul(an,cd),mul(cp,ad)),Lb=plus(mul(bp,dd),mul(dn,bd)),Rb=plus(mul(bn,dd),mul(dp,bd)),ha=le(La,Ra),hb=le(Lb,Rb),s1=mul(bd,dd),s2=mul(ad,cd),l1=mul(La,s1),r1=mul(Ra,s1),l2=mul(Lb,s2),r2=mul(Rb,s2),e1=le(l1,r1),e2=le(l2,r2),L=plus(mul(plus(mul(ap,bd),mul(bp,ad)),mul(cd,dd)),mul(plus(mul(cn,dd),mul(dn,cd)),mul(ad,bd))),R0=plus(mul(plus(mul(an,bd),mul(bn,ad)),mul(cd,dd)),mul(plus(mul(cp,dd),mul(dp,cd)),mul(ad,bd))),eqL=eq(plus(l1,l2),L),eqR=eq(plus(r1,r2),R0),g=le(L,R0)
const mulP=(h,a,b,s)=>['mp',le(s,s),['mp',h,['use','mul_le_mul',a,b,s,s],'hyp'],['use','le_refl',s]]
let proof=['have',e1,mulP(ha,La,Ra,s1),['have',e2,mulP(hb,Lb,Rb,s2),['have',eqL,'ring',['have',eqR,'ring',lin([e1,e2,eqL,eqR],g)]]]]
proof=['intro',['intro',proof]];for(let i=0;i<12;i++)proof=['gen',proof]
const f=wrap(12,[ha,hb],g),old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_add'),cross=json('.work/nnrat-complete/plans-signed-cross.json')[0],cut=json('.work/nnrat-complete/plans-signed-nncut.json')[0],full=old.proof,task=['pa',and(old.task[1],and(cross.task[1],and(f,cut.task[1]))),'?'],p=['library',full[1],['both',full[2],['both',cross.proof,['both',proof,cut.proof]]]],R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',A='Peanlib.RatAdditionBridge.',Lr='Peanlib.NNRatLiftSupport.',S='Peanlib.RatToNNAddLeSupport.'
const row={...old,name:'Rat.toNNRat_add_le',task,proof:p,ast:task[1],id:'ratnnaddle_'+sha(line(task)).slice(0,16),ratLiftSupport:true,ratSignedCross:true,ratToNNCut:true,ratAddLe:true,binders:['p','q'],args:[],normalizedType:'\u2200 {p q : Rat}, '+O+'nnle ('+Lr+'nnTo ('+A+'radd Replay.arithmetic.1 q p)) ('+A+'nnadd Replay.arithmetic.1 ('+Lr+'nnTo q) ('+Lr+'nnTo p))',host:S+'addToLe certificate.1 certificate.2.1 certificate.2.2.1 certificate.2.2.2 p q'}
save('.work/nnrat-complete/plans-signed-lift-addle.json',JSON.stringify([row]))