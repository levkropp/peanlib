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
const rows=[],N='PNat.XgcdType.',GS='Peanlib.SubgraphSupport.'
function make(name,arity,hs,goal,proof,args,host,normalizedType=null){for(const _ of hs)proof=['intro',proof];for(let i=0;i<arity;i++)proof=['gen',proof];const task=['pa',wrap(arity,hs,goal),'?'];rows.push({name:N+name,task,proof,ast:task[1],id:'xgcdstep_'+sha(line(task)).slice(0,16),binders:['u','h'],args,host,normalizedType})}
const w=v(8),x=v(7),y=v(6),z=v(5),a=v(4),b=v(3),q=v(2),r=v(1),p=v(0),W=s(w),Z=s(z),A=s(a),B=s(b)
const qr=eq(plus(mul(B,q),r),A),r0=eq(r,0),rN=not(r0),sub=(x,y,z)=>and(imp(le(y,x),eq(plus(y,z),x)),imp(le(x,y),eq(z,0)))
const qsub=sub(q,1,p),rsub=sub(r,1,p),qe=eq(plus(1,p),q),re=eq(s(p),r),posQ=lt(0,q),posR=lt(0,r)
function pos(x){const le0=le(x,0),zero=eq(x,0);return ['mp',not(le0),['use','rp_not_le',x,0],['intro',['mp',zero,'hyp',lin([le0],zero)]]]}
const bq0=eq(mul(B,q),mul(B,0)),b00=eq(mul(B,0),0),qNot=not(eq(q,0))
const notProof=['intro',['have',bq0,['congr',mul(shift(B),v(0)),q,0,'hyp'],['have',b00,'ring',lin([qr,r0,bq0,b00],'bot')]]]
const qEqProof=['have',qNot,notProof,['have',posQ,pos(q),['have',le(1,q),lin([posQ],le(1,q)),['mp',le(1,q),['left',qsub[2],'hyp'],'hyp']]]]
const rEqProof=['have',posR,pos(r),['have',le(1,r),lin([posR],le(1,r)),['have',eq(plus(1,p),r),['mp',le(1,r),['left',rsub[2],'hyp'],'hyp'],['trans',plus(1,p),'ring','hyp']]]]
const a0=v(4),b0=v(3),q0=v(2),r00=v(1),p0=v(0),A0=s(a0),B0=s(b0),qr0=eq(plus(mul(B0,q0),r00),A0)
const qeq=eq(q,plus(p,1)),qEqTargetProof=['have',qe,qEqProof,['trans',plus(1,p),['symm','hyp'],'ring']]
const qargs=['u.ap','u.bp','u.q','u.r','u.qp','('+GS+'splitNat (Nat.succ_pos u.bp) (u.ap+1))','h','('+GS+'subGraph u.q 1)']
// The compact proof above only mentions the five final coordinates, so its
// de Bruijn indices are identical for the smaller qp theorem.
make('qp_eq',5,[qr0,eq(r00,0),sub(q0,1,p0)],eq(q0,plus(p0,1)),qEqTargetProof,qargs,'certificate','∀ (u : PNat.XgcdType), u.r=0 → u.q=u.qp+1')
const coords=['u.wp','u.x','u.y','u.zp','u.ap','u.bp','u.q','u.r'],qrH='('+GS+'splitNat (Nat.succ_pos u.bp) (u.ap+1))'
const eqb=eq(mul(B,plus(p,1)),mul(B,q)),eqA=eq(mul(B,plus(p,1)),A)
const eB=['congr',mul(shift(B),v(0)),plus(p,1),q,['symm','hyp']]
const aProof=['have',eqb,eB,lin([eqb,qr,r0],eqA)]
const f1=plus(mul(W,B),mul(plus(mul(W,p),x),B)),f2=plus(mul(y,B),mul(plus(mul(y,p),Z),B)),orig1=plus(mul(W,A),mul(x,B)),orig2=plus(mul(y,A),mul(Z,B))
const c1=plus(mul(W,mul(B,plus(p,1))),mul(x,B)),c2=plus(mul(y,mul(B,plus(p,1))),mul(Z,B))
const fProof=['have',qeq,qEqTargetProof,['have',eqA,aProof,['both',['trans',c1,'ring',['congr',plus(mul(shift(W),v(0)),mul(shift(x),shift(B))),mul(B,plus(p,1)),A,'hyp']],['trans',c2,'ring',['congr',plus(mul(shift(y),v(0)),mul(shift(Z),shift(B))),mul(B,plus(p,1)),A,'hyp']]]]]
make('finish_v',9,[qr,r0,qsub],and(eq(f1,orig1),eq(f2,orig2)),fProof,[...coords,'u.qp',qrH,'h','('+GS+'subGraph u.q 1)'],'Prod.ext certificate.1 certificate.2')
const s1=plus(mul(plus(mul(y,q),Z),B),mul(y,s(p))),s2=plus(mul(plus(mul(W,q),x),B),mul(W,s(p))),s1r=plus(mul(plus(mul(y,q),Z),B),mul(y,r)),s2r=plus(mul(plus(mul(W,q),x),B),mul(W,r))
const C1=plus(mul(y,plus(mul(B,q),r)),mul(Z,B)),C2=plus(mul(W,plus(mul(B,q),r)),mul(x,B))
const step1=['trans',s1r,['congr',plus(mul(shift(plus(mul(y,q),Z)),shift(B)),mul(shift(y),v(0))),s(p),r,'hyp'],['trans',C1,'ring',['congr',plus(mul(shift(y),v(0)),mul(shift(Z),shift(B))),plus(mul(B,q),r),A,'hyp']]]
const step2=['trans',s2r,['congr',plus(mul(shift(plus(mul(W,q),x)),shift(B)),mul(shift(W),v(0))),s(p),r,'hyp'],['trans',C2,'ring',['congr',plus(mul(shift(W),v(0)),mul(shift(x),shift(B))),plus(mul(B,q),r),A,'hyp']]]
make('step_v',9,[qr,rN,rsub],and(eq(s1,orig2),eq(s2,orig1)),['have',re,rEqProof,['both',step1,step2]],[...coords,'(u.r-1)',qrH,'h','('+GS+'subGraph u.r 1)'],'Prod.ext certificate.1 certificate.2')
save('.work/pnat-complete/plans-xgcd-steps.json',JSON.stringify(rows));console.log('planned',rows.length)

