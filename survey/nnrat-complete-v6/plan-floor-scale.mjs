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
const n=v(6),d=v(5),g=v(4),a=v(3),b=v(2),q=v(1),p=v(0),gp=lt(0,g),bp=lt(0,b),gn=eq(mul(g,a),n),gd=eq(mul(g,b),d)
const Q=(x,m,q)=>and(imp(eq(m,0),eq(q,0)),imp(lt(0,m),['ex',and(lt(v(0),shift(m)),eq(plus(mul(shift(m),shift(q)),v(0)),shift(x)))]))
const Q0=Q(n,d,q),Q1=Q(a,b,p),alt=Q(n,d,p),dp=lt(0,d),posMul=['mp',bp,['mp',gp,['use','rp_mul_pos',g,b],'hyp'],'hyp'],dProof=['have',lt(0,mul(g,b)),posMul,lin([lt(0,mul(g,b)),gd],dp)]
const zeroPr=['intro',['absurd',lin([dp,eq(d,0)],'bot')]]
const ex=Q1[2][2],rel=ex[1]
const r=v(0),G=shift(g),B=shift(b),D=shift(d),P=shift(p),A=shift(a),N=shift(n),hr=rel[1],he=rel[2],r1=mul(G,r),p1=mul(r,G),p2=mul(B,G),p3=mul(G,B),ltm=lt(p1,p2),c1=eq(r1,p1),c2=eq(p2,p3),scaledLt=lt(r1,D)
const mulP=['mp',le(G,G),['mp',shift(gp),['mp',hr,['use','rp_mul_lt_mul',r,B,G,G],'hyp'],'hyp'],['use','le_refl',G]]
const ltP=['have',ltm,mulP,['have',c1,'ring',['have',c2,'ring',lin([ltm,c1,c2,shift(gd)],scaledLt)]]]
const eqSum=eq(plus(mul(D,P),r1),N),term1=plus(mul(mul(G,B),P),r1),term2=mul(G,plus(mul(B,P),r)),term3=mul(G,A)
const subD=['congr',plus(mul(v(0),shift(P)),shift(r1)),D,mul(G,B),['symm','hyp']]
const subA=['congr',mul(shift(G),v(0)),plus(mul(B,P),r),A,'hyp']
const sumP=['trans',term1,subD,['trans',term2,'ring',['trans',term3,subA,'hyp']]]
const posPr=['intro',['obtain',rel,['mp',bp,['right',Q1[1],'hyp'],'hyp'],['have',hr,['left',he,'hyp'],['have',he,['right',hr,'hyp'],['witness',r1,['both',ltP,sumP]]]]]]
const hs=[gp,bp,gn,gd,Q0,Q1],signTask=wrap(7,hs,eq(q,p))
let signP=['have',dp,dProof,['have',alt,['both',zeroPr,posPr],['mp',alt,['mp',Q0,['use','quotient_unique',n,d,q,p],'hyp'],'hyp']]]
for(const _ of hs)signP=['intro',signP];for(let i=0;i<7;i++)signP=['gen',signP]
const old=json('.work/nnrat-complete/plans-division-extra.json')[0],floor=json('.work/nnrat-complete/plans-floor.json').find(x=>x.name==='NNRat.floor_def'),full=old.proof,task=['pa',and(old.task[1],and(signTask,floor.task[1])),'?'],proof=['library',full[1],['both',full[2],['both',signP,floor.proof]]]
const R='Peanlib.RatCoreBridge.',B0='Peanlib.RatNormalizeBridge.',E='Peanlib.NNRatDivisionExtras.',DV='Peanlib.RatDivisionBridge.',DV2='Peanlib.NNRatDivisionSupport.',GS='Peanlib.SubgraphSupport.',num=R+'nnnum',den=R+'nnden',q0='('+B0+'nnDivNat n d)'
const row={...old,name:'NNRat.floor_natCast_div_natCast',task,proof,ast:task[1],id:'nnratfloorscale_'+sha(line(task)).slice(0,16),binders:['n','d'],args:[],host:'by\n    have eDiv : '+DV2+'nndiv certificate.1 ('+R+'nnNat n) ('+R+'nnNat d) = '+q0+' := Subtype.ext (('+DV+'rdivInt certificate.1 (Int.ofNat n) (Int.ofNat d)).trans ('+E+'normSignedNat n d))\n    let a := '+q0+'\n    have fcert := certificate.2.2 ('+num+' a) ('+den+' a) ('+num+' a/'+den+' a) ('+GS+'divGraph ('+num+' a) ('+den+' a))\n    have f : Rat.floor a.val = Int.ofNat ('+num+' a/'+den+' a) := by\n      unfold Rat.floor\n      split\n      · rename_i h; exact ('+R+'nnNumInt a).symm.trans (congrArg Int.ofNat (fcert h).symm)\n      · rw [← '+R+'nnNumInt a]; rfl\n    have same : '+num+' a/'+den+' a = n/d := by\n      by_cases hd : d=0\n      · have e := (congrArg ('+B0+'nnDivNat n) hd).trans ('+B0+'nnDivZero n)\n        exact (congrArg (fun t => '+num+' t/'+den+' t) e).trans (('+GS+'divGraph n d).1 hd).symm\n      · have e := '+B0+'nnDivScale n d hd\n        exact (certificate.2.1 n d (Nat.gcd n d) ('+num+' a) ('+den+' a) (n/d) ('+num+' a/'+den+' a) e.1 ('+R+'denPos a.val) e.2.1 e.2.2 ('+GS+'divGraph n d) ('+GS+'divGraph ('+num+' a) ('+den+' a))).symm\n    have ef := congrArg (fun r : '+R+'NNQ => (Rat.floor r.val).toNat) eDiv\n    have fn : (Rat.floor a.val).toNat = '+num+' a/'+den+' a := congrArg Int.toNat f\n    exact ef.trans (fn.trans same)',normalizedType:'∀ (n d : Nat), (Rat.floor ('+DV2+'nndiv Replay.arithmetic.1 ('+R+'nnNat n) ('+R+'nnNat d)).val).toNat=n/d'}
save('.work/nnrat-complete/plans-floor-scale.json',JSON.stringify([row]))


