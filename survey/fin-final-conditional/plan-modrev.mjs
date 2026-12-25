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
const m=v(8),n=v(7),x=v(6),xr=v(5),q=v(4),qp=v(3),r=v(2),rp=v(1),rr=v(0)
const h1=eq(plus(plus(x,xr),1),mul(m,n)),h2=eq(plus(mul(n,q),r),x),h3=eq(plus(mul(n,qp),rp),xr),h4=lt(r,n),h5=lt(rp,n),h6=eq(plus(plus(r,rr),1),n)
const hs=[h1,h2,h3,h4,h5,h6],Q=plus(q,qp),T=plus(plus(r,rp),1),prod=mul(Q,n),mn=mul(m,n),Tsum=eq(plus(prod,T),mn),ring1=eq(plus(mul(n,q),mul(n,qp)),prod),ring2=eq(mul(s(Q),n),plus(prod,n)),ring3=eq(mul(s(s(Q)),n),plus(plus(prod,n),n))
const lower=lt(Q,m),upper=lt(m,s(s(Q)))
function strict(notle,a,b,proof){return ['mp',notle,['use','rp_not_le',a,b],['intro',proof]]}
function mulle(a,b){return ['mp',le(n,n),['mp',le(a,b),['use','mul_le_mul',a,b,n,n],'hyp'],['use','le_refl',n]]}
const lowBad=le(m,Q),lowMul=le(mn,prod)
const lowProof=strict(not(lowBad),m,Q,['have',lowMul,mulle(m,Q),lin([Tsum,lowMul],'bot')])
const highBad=le(s(s(Q)),m),highMul=le(mul(s(s(Q)),n),mn)
const hiProof=strict(not(highBad),s(s(Q)),m,['have',highMul,mulle(s(s(Q)),m),lin([Tsum,highMul,ring3,h4,h5],'bot')])
const qm=eq(s(Q),m),qpm=eq(mul(s(Q),n),mn)
// The lifted abstraction preserves independent product atoms; congruence supplies multiplication equality.
const qpmProof=['congr',mul(v(0),shift(n)),s(Q),m,'hyp']
const goal=eq(rp,rr)
let proof=['have',ring1,'ring',['have',ring2,'ring',['have',ring3,'ring',['have',Tsum,lin([h1,h2,h3,ring1],Tsum),['have',lower,lowProof,['have',upper,hiProof,['have',qm,lin([lower,upper],qm),['have',qpm,qpmProof,lin([Tsum,ring2,qpm,h6],goal)]]]]]]]]
for(const h of hs)proof=['intro',proof];for(let i=0;i<9;i++)proof=['gen',proof]
const task=['pa',wrap(9,hs,goal),'?'],G0='Peanlib.SubgraphSupport.'
const N='(Nat.pos_of_ne_zero (fun e => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (congrArg (m*·) e))))'
const rev='(i.rev)',mod='(⟨i.val%n,Nat.mod_lt i.val '+N+'⟩ : Fin n)',mrev='(⟨i.rev.val%n,Nat.mod_lt i.rev.val '+N+'⟩ : Fin n)',rmod='('+mod+'.rev)'
const args=['m','n','i.val',rev+'.val','(i.val/n)','(i.rev.val/n)',mod+'.val',mrev+'.val',rmod+'.val','(by have h := ('+G0+'subGraph (m*n) (Nat.succ i.val)).1 i.isLt; exact (Nat.add_assoc i.val i.rev.val 1).trans ((congrArg (i.val + ·) (Nat.add_comm i.rev.val 1)).trans ((Nat.add_assoc i.val 1 i.rev.val).symm.trans h)))','('+G0+'splitNat '+N+' i.val)','('+G0+'splitNat '+N+' i.rev.val)',mod+'.isLt',mrev+'.isLt','(by have h := ('+G0+'subGraph n (Nat.succ '+mod+'.val)).1 '+mod+'.isLt; exact (Nat.add_assoc '+mod+'.val '+rmod+'.val 1).trans ((congrArg ('+mod+'.val + ·) (Nat.add_comm '+rmod+'.val 1)).trans ((Nat.add_assoc '+mod+'.val 1 '+rmod+'.val).symm.trans h)))']
const row={name:'Fin.modNat_rev',binders:['n','m','i'],args,host:'Fin.eq_of_val_eq certificate',normalizedType:'∀ {n m : Nat} (i : Fin (m*n)), '+mrev+' = '+rmod,task,proof,ast:task[1],id:'modrev_'+sha(line(task)).slice(0,16)}
save('.work/fin-gcd6/plans-modrev.json',JSON.stringify([row]));console.log('planned',JSON.stringify(proof).length)


