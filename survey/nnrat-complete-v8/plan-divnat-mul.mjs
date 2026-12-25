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
import {readFileSync} from 'node:fs'
const n1=v(9),n2=v(8),d1=v(7),d2=v(6),g1=v(5),g2=v(4),a=v(3),b=v(2),c=v(1),d=v(0),h1=eq(mul(g1,a),n1),h2=eq(mul(g1,b),d1),h3=eq(mul(g2,c),n2),h4=eq(mul(g2,d),d2)
const L=mul(mul(a,c),mul(d1,d2)),t1=mul(mul(a,c),mul(mul(g1,b),d2)),t2=mul(mul(a,c),mul(mul(g1,b),mul(g2,d))),t3=mul(mul(mul(g1,a),mul(g2,c)),mul(b,d)),t4=mul(mul(n1,mul(g2,c)),mul(b,d)),R0=mul(mul(n1,n2),mul(b,d))
const p1=['congr',mul(shift(mul(a,c)),mul(v(0),shift(d2))),d1,mul(g1,b),['symm','hyp']],p2=['congr',mul(shift(mul(a,c)),mul(shift(mul(g1,b)),v(0))),d2,mul(g2,d),['symm','hyp']],p3=['congr',mul(mul(v(0),shift(mul(g2,c))),shift(mul(b,d))),mul(g1,a),n1,'hyp'],p4=['congr',mul(mul(shift(n1),v(0)),shift(mul(b,d))),mul(g2,c),n2,'hyp']
const ringF=wrap(10,[h1,h2,h3,h4],eq(L,R0));let ringP=['trans',t1,p1,['trans',t2,p2,['trans',t3,'ring',['trans',t4,p3,p4]]]];for(let i=0;i<4;i++)ringP=['intro',ringP];for(let i=0;i<10;i++)ringP=['gen',ringP]
const g=v(2),p=v(1),q=v(0),gp=lt(0,g),p0=eq(p,0),e0=eq(mul(g,p),0),dvd=(a,b)=>['ex',eq(mul(shift(a),v(0)),shift(b))],cp=['all',imp(dvd(v(0),shift(p)),imp(dvd(v(0),shift(q)),eq(v(0),1)))],ltP=lt(0,p),not0=not(p0),notLe=not(le(p,0))
const zp=['dne',['intro',['have',ltP,['mp',notLe,['use','rp_not_le',p,0],['intro',['mp',p0,'hyp',lin([le(p,0)],p0)]]],['have',lt(0,mul(g,p)),['mp',ltP,['mp',gp,['use','rp_mul_pos',g,p],'hyp'],'hyp'],lin([e0,lt(0,mul(g,p))],'bot')]]]]
const pd=dvd(q,p),qd=dvd(q,q),q1=['mp',qd,['mp',pd,['spec',cp[1],q,'hyp'],['witness',0,['trans',0,'ring',['symm','hyp']]]],['witness',1,'ring']]
const zeroF=wrap(3,[gp,e0,cp],and(p0,eq(q,1)));let zeroP=['have',p0,zp,['both','hyp',q1]];for(let i=0;i<3;i++)zeroP=['intro',zeroP];for(let i=0;i<3;i++)zeroP=['gen',zeroP]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_mul'),b0='C:/Users/Med/peanlib/survey/rat-normalize/receipts/rat_norm_cross_iff/',norm=JSON.parse(readFileSync(b0+'task.json')),nf=JSON.parse(readFileSync(b0+'proof.json'))[2],known=new Set(json('pa.json').map(x=>x[0])),customN=nf[0]==='library'?nf[1].filter(x=>!known.has(x[0])):[],bodyN=nf[0]==='library'?nf[2]:nf,oldP=old.proof
const seen=new Set(oldP[1].map(x=>x[0])),task=['pa',and(old.task[1],and(norm[1],and(ringF,zeroF))),'?'],proof=['library',[...oldP[1],...customN.filter(x=>!seen.has(x[0]))],['both',oldP[2],['both',bodyN,['both',ringP,zeroP]]]]
const R='Peanlib.RatCoreBridge.',N='Peanlib.RatNormalizeBridge.',P='Peanlib.RatProductBridge.',num=R+'nnnum',den=R+'nnden',nn=N+'nnDivNat',C=R+'reducedRealize',DP=R+'denPos'
const Q=R+'NNQ',nnx='('+nn+' n1 d1)',nny='('+nn+' n2 d2)',raw='('+nn+' (n1*n2) (d1*d2))'
const host='by\n    let a := '+nnx+'\n    let b := '+nny+'\n    have mulE := '+P+'nnProductNorm certificate.1 a b\n    have znum (d : Nat) : '+nn+' 0 d = '+R+'nnzero := by\n      by_cases h : d=0\n      · exact (congrArg ('+nn+' 0) h).trans ('+N+'nnDivZero 0)\n      · let u := '+nn+' 0 d\n        have e := '+N+'nnDivScale 0 d h\n        have k := certificate.2.2.2 (Nat.gcd 0 d) ('+num+' u) ('+den+' u) e.1 e.2.1 ('+C+' _ _ u.val.reduced)\n        exact '+R+'nnZeroOfAbsDen k.1 k.2\n    by_cases h1 : d1=0\n    · have za : a='+R+'nnzero := (congrArg ('+nn+' n1) h1).trans ('+N+'nnDivZero n1)\n      have e1 := congrArg '+num+' za\n      have l := (congrArg (fun t => '+nn+' t ('+den+' a*'+den+' b)) ((congrArg (fun t => t*'+num+' b) e1).trans (Nat.zero_mul _))).trans (znum _)\n      have r := (congrArg ('+nn+' (n1*n2)) ((congrArg (fun t => t*d2) h1).trans (Nat.zero_mul _))).trans ('+N+'nnDivZero (n1*n2))\n      exact mulE.trans (l.trans r.symm)\n    · by_cases h2 : d2=0\n      · have zb : b='+R+'nnzero := (congrArg ('+nn+' n2) h2).trans ('+N+'nnDivZero n2)\n        have e2 := congrArg '+num+' zb\n        have l := (congrArg (fun t => '+nn+' t ('+den+' a*'+den+' b)) ((congrArg (fun t => '+num+' a*t) e2).trans (Nat.mul_zero _))).trans (znum _)\n        have r := (congrArg ('+nn+' (n1*n2)) ((congrArg (fun t => d1*t) h2).trans (Nat.mul_zero _))).trans ('+N+'nnDivZero (n1*n2))\n        exact mulE.trans (l.trans r.symm)\n      · have ha := '+N+'nnDivScale n1 d1 h1\n        have hb := '+N+'nnDivScale n2 d2 h2\n        let u := '+num+' a*'+num+' b\n        let v := '+den+' a*'+den+' b\n        let x := '+nn+' u v\n        let y := '+raw+'\n        have hv : v≠0 := Nat.ne_of_gt (Nat.mul_pos ('+DP+' a.val) ('+DP+' b.val))\n        have hD : d1*d2≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2))\n        have hx := '+N+'nnDivScale u v hv\n        have hy := '+N+'nnDivScale (n1*n2) (d1*d2) hD\n        have cross := certificate.2.2.1 n1 n2 d1 d2 (Nat.gcd n1 d1) (Nat.gcd n2 d2) ('+num+' a) ('+den+' a) ('+num+' b) ('+den+' b) ha.2.1 ha.2.2 hb.2.1 hb.2.2\n        have e := certificate.2.1 u v (n1*n2) (d1*d2) (Nat.gcd u v) (Nat.gcd (n1*n2) (d1*d2)) ('+num+' x) ('+den+' x) ('+num+' y) ('+den+' y) hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 ('+C+' _ _ x.val.reduced) ('+C+' _ _ y.val.reduced) ('+DP+' x.val) ('+DP+' y.val)\n        exact mulE.trans ('+R+'nnFields (e.mp cross).1 (e.mp cross).2)'
const row={...old,name:'NNRat.divNat_mul_divNat',task,proof,ast:task[1],id:'nnratdivmul_'+sha(line(task)).slice(0,16),binders:['n1','n2','d1','d2'],args:[],host,normalizedType:'∀ (n1 n2 : Nat) {d1 d2 : Nat}, '+P+'nnmul Replay.arithmetic.1 '+nnx+' '+nny+' = '+raw}
save('.work/nnrat-complete/plans-divnat-mul.json',JSON.stringify([row]))
