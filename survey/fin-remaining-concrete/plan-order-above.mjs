import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),atom=a=>Array.isArray(a)&&['=','lt','le'].includes(a[0]),wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
let steps=0
function solve(n,hs,g,depth=0){
 if(depth>35||++steps>3000)return null
 if(hs.some(x=>same(x,g)))return 'hyp'
 if(g?.[0]==='iff'||g?.[0]==='and'){
  const p=g[0]==='iff'?solve(n,[...hs,g[1]],g[2],depth+1):solve(n,hs,g[1],depth+1)
  const q=g[0]==='iff'?solve(n,[...hs,g[2]],g[1],depth+1):solve(n,hs,g[2],depth+1)
  if(p&&q)return ['both',g[0]==='iff'?['intro',p]:p,g[0]==='iff'?['intro',q]:q]
  return null
 }
 if(g?.[0]==='not'||g?.[0]==='imp'){let p=solve(n,[...hs,g[1]],g[0]==='not'?'bot':g[2],depth+1);return p&&['intro',p]}
 function linear(goal){const rels=hs.filter(atom);let p=linearScript(wrap(n,rels,goal)).proof;if(!p)return null;for(let i=0;i<n+rels.length;i++)p=p[1];return p}
 if(atom(g)||g==='bot'){const p=linear(g);if(p)return p}
 if(g==='bot')for(const h of hs)if(h?.[0]==='not'&&atom(h[1])){let p=linear(h[1]);if(p)return ['mp',h[1],'hyp',p]}
 for(const h of hs)if(h?.[0]==='and'&&(!hs.some(q=>same(q,h[1]))||!hs.some(q=>same(q,h[2])))){let p=solve(n,[...hs,h[1],h[2]],g,depth+1);if(p)return ['have',h[1],['left',h[2],'hyp'],['have',h[2],['right',h[1],'hyp'],p]];return null}
 for(const h of hs)if(h?.[0]==='not'&&['lt','le'].includes(h[1]?.[0])){let q=[h[1][0]==='lt'?'le':'lt',h[1][2],h[1][1]];if(!hs.some(x=>same(x,q))){let p=solve(n,[...hs,q],g,depth+1);if(p)return ['have',q,['mp',h,['use',h[1][0]==='lt'?'rp_not_lt':'rp_not_le',h[1][1],h[1][2]],'hyp'],p];return null}}
 for(const h of hs)if(h?.[0]==='imp'&&atom(h[1])&&!hs.some(q=>same(q,h[2]))){const p=linear(h[1]);if(p){const q=solve(n,[...hs,h[2]],g,depth+1);if(q)return ['have',h[2],['mp',h[1],'hyp',p],q];return null}}
 // Any remaining unknown strict guard can be decided in PA (not by host axioms).
 for(const h of hs)if(h?.[0]==='imp'&&h[1]?.[0]==='lt'){const p=h[1],np=not(p);if(hs.some(q=>same(q,p)||same(q,np))||linear(p)||linear(le(p[2],p[1])))continue;const yes=solve(n,[...hs,p],g,depth+1),no=yes&&solve(n,[...hs,np],g,depth+1);if(yes&&no)return ['dne',['intro',['mp',np,['intro',['mp',g,'hyp',no]],['intro',['mp',g,'hyp',yes]]]]];return null}
 if(atom(g)){const p=linear('bot');if(p)return ['absurd',p]}
 return null
}
const cands=new Set(read('.work/fin-gcd6/names.txt').trim().split('\n')),rows=[]
const p=V('p'),i=V('i'),j=V('j'),a=V('a'),b=V('b'),n=V('n')
const graph=(p,i)=>'(Peanlib.FinAboveSupport.aboveGraph '+p+' '+i+')'
const out=(p,i)=>'('+p+'.succAbove '+i+').val'
const eqHost='Fin.eq_of_val_eq certificate'
function add(name,vars,hs,goal,binders,args,host,normalizedType=null){
 name='Fin.'+name;if(!cands.has(name))return
 const lower=t=>t&&typeof t==='object'&&!Array.isArray(t)?['v',vars.length-1-vars.indexOf(t.v)]:Array.isArray(t)?t.map(lower):t
 const h=hs.map(lower),g=lower(goal);steps=0;let proof=solve(vars.length,h,g)
 if(!proof){console.log('unproved',name,steps);return}
 for(let k=0;k<h.length;k++)proof=['intro',proof];for(let k=0;k<vars.length;k++)proof=['gen',proof]
 const task=['pa',wrap(vars.length,h,g),'?']
 rows.push({name,binders,args,host,normalizedType,task,proof,ast:task[1],id:'above_'+sha(line(task)).slice(0,16),aboveSupport:true})
}
const args2=['p.val','i.val','j.val','(p.succAbove i).val','(p.succAbove j).val',graph('p','i'),graph('p','j')],h2=[G(p,i,a),G(p,j,b)]
add('succAbove_inj',['p','i','j','a','b'],h2,iff(eq(a,b),eq(i,j)),['n','p','i','j'],args2,'Iff.intro (fun h => Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val h))) (fun h => Fin.eq_of_val_eq (certificate.mpr (congrArg Fin.val h)))')
for(const [name,r,op]of [['succAbove_le_succAbove_iff',le,'≤'],['succAbove_lt_succAbove_iff',lt,'<']])add(name,['p','i','j','a','b'],h2,iff(r(a,b),r(i,j)),['n','p','i','j'],args2,'certificate','∀ {n : Nat} {p : Fin (n+1)} {i j : Fin n}, (p.succAbove i).val '+op+' (p.succAbove j).val ↔ i.val '+op+' j.val')
save('.work/fin-gcd6/plans-order-above.json',pretty(rows));console.log('planned',rows.length)
