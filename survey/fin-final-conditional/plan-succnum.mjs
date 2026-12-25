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
function compactLinear(n,hs,goal){
 const unique=[...new Map(hs.filter(linearRel).map(h=>[JSON.stringify(h),h])).values()]
 if(unique.some(x=>same(x,goal)))return 'hyp'
 function build(rels){
  const used=new Set();function visit(x){if(Array.isArray(x)){if(x[0]==='v')used.add(x[1]);else for(const t of x.slice(1))visit(t)}};rels.forEach(visit);visit(goal)
  const obs=[...used].sort((a,b)=>a-b),map=new Map(obs.map((x,i)=>[x,i]))
  const compact=t=>Array.isArray(t)?t[0]==='v'?['v',map.get(t[1])]:[t[0],...t.slice(1).map(compact)]:t
  let f=wrap(obs.length,rels.map(compact),compact(goal)),d=linearScript(f).proof
  if(!d)return null
  for(const x of [...obs].reverse()){let body=f[1],term=['v',x];d=['spec',body,term,d];f=instantiate(body,term)}
  for(const h of rels){if(!same(f[1],h))throw Error('compact specialization mismatch');d=['mp',h,d,'hyp'];f=f[2]}
  if(!same(f,goal))throw Error('compact goal mismatch')
  return d
 }
 for(const h of unique){const p=build([h]);if(p)return p}
 for(let a=0;a<unique.length;a++)for(let b=a+1;b<unique.length;b++){const p=build([unique[a],unique[b]]);if(p)return p}
 let rels=unique.slice(),proof=build(rels);if(!proof)return null
 for(let k=rels.length-1;k>=0;k--){const r=rels.filter((_,i)=>i!==k),p=build(r);if(p){rels=r;proof=p}}
 return proof
}


let steps=0
function solve(n,hs,g,depth=0){
 if(depth>50||++steps>4000)return null
 if(hs.some(x=>same(x,g)))return 'hyp'
 if(g?.[0]==='iff'||g?.[0]==='and'){
  const p=g[0]==='iff'?solve(n,[...hs,g[1]],g[2],depth+1):solve(n,hs,g[1],depth+1)
  const q=g[0]==='iff'?solve(n,[...hs,g[2]],g[1],depth+1):solve(n,hs,g[2],depth+1)
  if(p&&q)return ['both',g[0]==='iff'?['intro',p]:p,g[0]==='iff'?['intro',q]:q]
  return null
 }
 if(g?.[0]==='not'||g?.[0]==='imp'){let p=solve(n,[...hs,g[1]],g[0]==='not'?'bot':g[2],depth+1);return p&&['intro',p]}
 function linear(goal){return compactLinear(n,hs,goal)}
 if(atom(g)||g==='bot'){const p=linear(g);if(p)return p}
 for(const h of hs)if(h?.[0]==='not'&&atom(h[1])){let p=linear(h[1]);if(p){let d=['mp',h[1],'hyp',p];return g==='bot'?d:['absurd',d]}}
 for(const h of hs)if(h?.[0]==='and'&&(!hs.some(q=>same(q,h[1]))||!hs.some(q=>same(q,h[2])))){let p=solve(n,[...hs,h[1],h[2]],g,depth+1);if(p)return ['have',h[1],['left',h[2],'hyp'],['have',h[2],['right',h[1],'hyp'],p]];return null}
 for(const h of hs)if(h?.[0]==='not'&&['lt','le'].includes(h[1]?.[0])){let q=[h[1][0]==='lt'?'le':'lt',h[1][2],h[1][1]];if(!hs.some(x=>same(x,q))){let p=solve(n,[...hs,q],g,depth+1);if(p)return ['have',q,['mp',h,['use',h[1][0]==='lt'?'rp_not_lt':'rp_not_le',h[1][1],h[1][2]],'hyp'],p];return null}}
 for(const h of hs)if(h?.[0]==='imp'&&atom(h[1])&&!hs.some(q=>same(q,h[2]))){const p=linear(h[1]);if(p){const q=solve(n,[...hs,h[2]],g,depth+1);if(q)return ['have',h[2],['mp',h[1],'hyp',p],q];return null}}
 // Any remaining unknown strict guard can be decided in PA (not by host axioms).
 for(const h of hs)if(h?.[0]==='imp'&&h[1]?.[0]==='lt'){const p=h[1],np=not(p);if(hs.some(q=>same(q,p)||same(q,np))||linear(p)||linear(le(p[2],p[1])))continue;const yes=solve(n,[...hs,p],g,depth+1),no=yes&&solve(n,[...hs,np],g,depth+1);if(yes&&no)return ['dne',['intro',['mp',np,['intro',['mp',g,'hyp',no]],['intro',['mp',g,'hyp',yes]]]]];return null}
 if(atom(g)){const p=linear('bot');if(p)return ['absurd',p]}
 return null
}
const cands=new Set(read('.work/fin-gcd6/names.txt').trim().split('\n')),rows=[]
function add(name,vars,hs,goal,binders,args,host,normalizedType=null){
 name='Fin.'+name;if(!cands.has(name))return
 const lower=t=>t&&typeof t==='object'&&!Array.isArray(t)?['v',vars.length-1-vars.indexOf(t.v)]:Array.isArray(t)?t.map(lower):t
 const h=hs.map(lower),g=lower(goal);steps=0;let proof=solve(vars.length,h,g)
 if(!proof){console.log('unproved',name,steps);return}
 for(let k=0;k<h.length;k++)proof=['intro',proof];for(let k=0;k<vars.length;k++)proof=['gen',proof]
 const task=['pa',wrap(vars.length,h,g),'?']
 rows.push({name,binders,args,host,normalizedType,task,proof,ast:task[1],id:'comp_'+sha(line(task)).slice(0,16),predSupport:true})
}

const p=V('p'),i=V('i'),a=V('a'),b=V('b'),j=V('j'),N='Peanlib.FinAboveSupport.',SG=(p,i)=>'('+N+'aboveGraph '+p+' '+i+')',SA=(p,i)=>'('+p+'.succAbove '+i+')',val=x=>x+'.val',H='Fin.eq_of_val_eq certificate'
const GS='Peanlib.SubgraphSupport.',pos='(Nat.pos_of_ne_zero inst.out)',pos1='(Nat.zero_lt_succ n)',Z=(k,n,h)=>'(⟨'+k+'%'+n+',Nat.mod_lt '+k+' '+h+'⟩ : Fin '+n+')',z=Z('0','n',pos),z1=Z('0','(n+1)',pos1),one=Z('1','(n+1)',pos1)
const onePos='(Nat.succ_lt_succ '+pos+')',me='(Peanlib.Compare.splitUnique (Nat.mod_lt 1 '+pos1+') '+onePos+' (('+GS+'splitNat '+pos1+' 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+1)).symm)))).2'
{
 const out=SA('p','i')
 add('succAbove_pos',['p','i','a'],[G(p,i,a),lt(0,i)],lt(0,a),['n','inst','p','i','h'],['p.val','i.val',val(out),SG('p','i'),'((Nat.zero_mod n) ▸ (show 0%n<i.val from h))'],'show 0%(n+1)<'+val(out)+' from (Nat.zero_mod (n+1)).symm ▸ certificate','∀ {n : Nat} [inst : NeZero n] (p : Fin (n+1)) (i : Fin n), 0%n<i.val → 0%(n+1)<'+val(out))
}
{
 const out=SA('i.succ',z)
 add('succ_succAbove_zero',['p','i','a'],[G(s(p),i,a),eq(i,0)],eq(a,0),['n','inst','i'],['i.val',val(z),val(out),SG('i.succ',z),'(Nat.zero_mod n)'],'Fin.eq_of_val_eq (certificate.trans (Nat.zero_mod (n+1)).symm)','∀ {n : Nat} [inst : NeZero n] (i : Fin n), '+out+' = '+z1)
}
{
 const out=SA('i',z),out1=SA('i.succ',one)
 add('succ_succAbove_one',['p','i','j','a','b'],[G(p,i,a),G(s(p),j,b),eq(j,s(i))],eq(b,s(a)),['n','inst','i'],['i.val',val(z),val(one),val(out),val(out1),SG('i',z),SG('i.succ',one),'('+me+'.trans (congrArg Nat.succ (Nat.zero_mod n)).symm)'],H,'∀ {n : Nat} [inst : NeZero n] (i : Fin (n+1)), '+out1+' = '+out+'.succ')
}
save('.work/fin-gcd6/plans-succnum.json',JSON.stringify(rows));console.log('planned',rows.length)
