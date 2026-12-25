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
const m=v(9),u=v(8),v0=v(7),one=v(6),s0=v(5),s1=v(4),w0=v(3),w1=v(2),r0=v(1),r1=v(0)
const R=(x,m,r)=>and(imp(eq(m,0),eq(r,x)),imp(lt(0,m),and(lt(r,m),['ex',eq(plus(mul(shift(m),v(0)),shift(r)),shift(x))])))
const S=(x,y,z)=>and(imp(le(y,x),eq(plus(y,z),x)),imp(le(x,y),eq(z,0)))
const h=lt(u,v0),hv=lt(v0,m),mod1=R(s(u),m,one),h0=eq(plus(u,s0),m),h1=eq(plus(one,s1),m),hw0=eq(plus(u,w0),v0),sw1=S(v0,one,w1),r0G=R(plus(s0,v0),m,r0),r1G=R(plus(s1,v0),m,r1)
const hs=[h,hv,mod1,h0,h1,hw0,sw1,r0G,r1G],u1=eq(one,s(u)),bnd=lt(s(u),m),alt1=R(s(u),m,s(u))
const oneProof=['have',bnd,lin([h,hv],bnd),['have',alt1,['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]],['mp',alt1,['mp',mod1,['use','remainder_unique',s(u),m,one,s(u)],'hyp'],'hyp']]]
const oneLe=le(one,v0),hw1=eq(plus(one,w1),v0),w1Proof=['have',oneLe,lin([h,u1],oneLe),['mp',oneLe,['left',sw1[2],'hyp'],'hyp']]
function subRem(x,m,r,w,graph,hSub,hW){
 const rb=lt(w,m),qeq=eq(plus(m,w),x),alt=R(x,m,w),rr=eq(r,w)
 const rrProof=['have',rb,lin([hv,hW],rb),['have',qeq,lin([hSub,hW],qeq),['have',alt,['both',['intro',lin([qeq,eq(m,0)],eq(w,x))],['intro',['both','hyp',['witness',1,['trans',plus(m,w),'ring','hyp']]]]],['mp',alt,['mp',graph,['use','remainder_unique',x,m,r,w],'hyp'],'hyp']]]]
 return {rr,proof:rrProof}
}
const P0=subRem(plus(s0,v0),m,r0,w0,r0G,h0,hw0),P1=subRem(plus(s1,v0),m,r1,w1,r1G,h1,hw1),goal=lt(r1,r0)
let proof=['have',u1,oneProof,['have',hw1,w1Proof,['have',P0.rr,P0.proof,['have',P1.rr,P1.proof,lin([u1,hw0,hw1,P0.rr,P1.rr],goal)]]]]
for(const _ of hs)proof=['intro',proof];for(let i=0;i<10;i++)proof=['gen',proof]
const task=['pa',wrap(10,hs,goal),'?'],GS='Peanlib.SubgraphSupport.'
const mL='(n+2)',oneL='((u.val+1)%(n+2))',u1L='(u+1)',r0L='((n+2-u.val+v0.val)%(n+2))',r1L='((n+2-'+oneL+'+v0.val)%(n+2))',sub=(m,b,pr)=>'(('+GS+'subGraph '+m+' '+b+').1 '+pr+')'
// (1 : Fin (n+2)).val is not definitionally 1 for symbolic n; use a clean
// proof from quotient uniqueness to transport its arithmetic value.
const oneEq='(Peanlib.Compare.splitUnique (Nat.mod_lt 1 (Nat.zero_lt_succ (n+1))) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (('+GS+'splitNat (Nat.zero_lt_succ (n+1)) 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+2)).symm)))).2'
const raw1='((u.val+(1%(n+2)))%(n+2))'
const row={name:'Fin.sub_succ_le_sub_of_le',task,proof,ast:task[1],id:'finsubstep_'+sha(line(task)).slice(0,16),binders:['n','u','v0','h'],args:[mL,'u.val','v0.val',raw1,'(n+2-u.val)','(n+2-'+raw1+')','(v0.val-u.val)','(v0.val-'+raw1+')',r0L,'((n+2-'+raw1+'+v0.val)%(n+2))','h','v0.isLt','(by rw ['+oneEq+']; exact '+GS+'modGraph (u.val+1) (n+2))',sub(mL,'u.val','(Nat.le_of_lt u.isLt)'),sub(mL,raw1,'(Nat.le_of_lt (Nat.mod_lt _ (Nat.zero_lt_succ (n+1))))'),sub('v0.val','u.val','(Nat.le_of_lt h)'),'('+GS+'subGraph v0.val '+raw1+')','('+GS+'modGraph (n+2-u.val+v0.val) (n+2))','('+GS+'modGraph (n+2-'+raw1+'+v0.val) (n+2))'],host:'certificate',normalizedType:'∀ {n : Nat} {u v0 : Fin (n+2)}, u.val<v0.val → ((n+2-'+raw1+'+v0.val)%(n+2)) < '+r0L}
save('.work/fin-gcd6/plans-substep.json',JSON.stringify([row]));console.log('planned',JSON.stringify(proof).length)

