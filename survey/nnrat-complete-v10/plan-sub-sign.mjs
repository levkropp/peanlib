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
const a=v(6),ad=v(5),b=v(4),bd=v(3),p=v(2),m=v(1),rd=v(0),A=mul(a,bd),B=mul(b,ad)
const hdA=lt(0,ad),hdB=lt(0,bd),hab=le(B,A),P=mul(mul(p,ad),bd),M=mul(mul(m,ad),bd),X=mul(B,rd),Y=mul(A,rd),cross=eq(plus(P,X),plus(M,Y)),goal=le(m,p),ltpm=lt(p,m)
const pm1=lt(mul(p,ad),mul(m,ad)),pm2=lt(P,M),leXY=le(X,Y)
const strict=(x,y,d,h)=>['mp',le(d,d),['mp',lt(0,d),['mp',h,['use','rp_mul_lt_mul',x,y,d,d],'hyp'],'hyp'],['use','le_refl',d]]
const leMul=(x,y,d,h)=>['mp',le(d,d),['mp',h,['use','mul_le_mul',x,y,d,d],'hyp'],['use','le_refl',d]]
const hNot=not(goal),sgHs=[hdA,hdB,hab,cross],signF=wrap(7,sgHs,goal)
let signP=['dne',['intro',['have',ltpm,['mp',hNot,['use','rp_not_le',m,p],'hyp'],['have',pm1,strict(p,m,ad,ltpm),['have',pm2,strict(mul(p,ad),mul(m,ad),bd,pm1),['have',leXY,leMul(B,A,rd,hab),lin([pm2,leXY,cross],'bot')]]]]]]
for(const _ of sgHs)signP=['intro',signP];for(let i=0;i<7;i++)signP=['gen',signP]
const add=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_add'),lift=json('.work/nnrat-complete/plans-lift.json')[0],task=['pa',and(add.task[1],and(signF,lift.task[1])),'?']
const full=add.proof,proof=['library',full[1],['both',full[2],['both',signP,lift.proof]]]
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',A0='Peanlib.RatAdditionBridge.',L='Peanlib.NNRatLiftSupport.',S='Peanlib.NNRatSubSupport.',N=R+'NNQ',sub='('+A0+'rsub Replay.arithmetic.1 a.val b.val)'
const host='by\n    let z := '+A0+'rsub certificate.1 a.val b.val\n    have ab : '+R+'nnnum b*'+R+'nnden a ≤ '+R+'nnnum a*'+R+'nnden b := by\n      have e := ('+O+'nnLeRaw b a).mp h\n      simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] using e\n    have hz := certificate.2.1 ('+R+'nnnum a) ('+R+'nnden a) ('+R+'nnnum b) ('+R+'nnden b) ('+O+'ipos z.num) ('+O+'ineg z.num) z.den ('+R+'denPos a.val) ('+R+'denPos b.val) ab ('+S+'subCrossNat certificate.1 a b)\n    have hnonneg : '+R+'rle '+R+'rzero z := by\n      apply ('+O+'ratLeCross '+R+'rzero z).mpr\n      change 0*z.den+'+O+'ineg z.num*1 ≤ 0*z.den+'+O+'ipos z.num*1\n      simpa only [Nat.zero_mul,Nat.mul_one,Nat.zero_add] using hz\n    let q : '+N+' := ⟨z,hnonneg⟩\n    exact congrArg Subtype.val ('+S+'liftRealize certificate.2.2 q)'
const row={...add,name:'NNRat.coe_sub',task,proof,ast:task[1],id:'nnratsub_'+sha(line(task)).slice(0,16),ratLiftSupport:true,ratSubSupport:true,binders:['a','b','h'],args:[],host,normalizedType:'∀ {a b : '+N+'}, '+O+'nnle b a → ('+L+'nnTo '+sub+').val = '+sub}
save('.work/nnrat-complete/plans-sub-sign.json',JSON.stringify([row]))
