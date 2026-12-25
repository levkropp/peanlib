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
function add(name,vars,hs,goal,binders,args,host,normalizedType=null){
 name='Fin.'+name;if(!cands.has(name))return
 const lower=t=>t&&typeof t==='object'&&!Array.isArray(t)?['v',vars.length-1-vars.indexOf(t.v)]:Array.isArray(t)?t.map(lower):t
 const h=hs.map(lower),g=lower(goal);steps=0;let proof=solve(vars.length,h,g)
 if(!proof){console.log('unproved',name,steps);return}
 for(let k=0;k<h.length;k++)proof=['intro',proof];for(let k=0;k<vars.length;k++)proof=['gen',proof]
 const task=['pa',wrap(vars.length,h,g),'?']
 rows.push({name,binders,args,host,normalizedType,task,proof,ast:task[1],id:'pred_'+sha(line(task)).slice(0,16),predSupport:true})
}

const p=V('p'),q=V('q'),i=V('i'),j=V('j'),a=V('a'),b=V('b'),n=V('n')
const P=(p,i,a)=>and(imp(lt(p,i),eq(plus(a,1),i)),imp(le(i,p),eq(a,i)))
const ns='Peanlib.FinAboveSupport.',A=ns+'predAboveClean',C=ns+'predClean',H=ns+'predCleanPositive',AP=(p,i)=>'('+A+' '+p+' '+i+')',CP=(i,h)=>'('+C+' '+i+' '+h+')',PG=(p,i)=>'('+ns+'predAboveGraph '+p+' '+i+')',CG=(i,h)=>'('+ns+'predCleanGraph '+i+' '+h+')'
const value=s=>s+'.val', eqHost='Fin.eq_of_val_eq certificate', bound='(Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)', bind=['n','p','i','h']
const defaultArgs=['p.val','i.val',value(AP('p','i')),PG('p','i')],normalized=(head,tail)=>'∀ {n : Nat} '+head+', '+tail
const F='(⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))',f='(⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)'
const Z='(Nat.zero_mod n)',Zp='(Nat.zero_mod (n+1))',nonzero='(fun e => h (Fin.eq_of_val_eq (e.trans '+Zp+'.symm)))'
const pos='(Nat.pos_of_ne_zero '+nonzero+')'
add('predAbove_right_zero',['p','i','a'],[P(p,i,a),eq(i,0)],eq(a,0),['n','inst','p'],['p.val',F+'.val',value(AP('p',F)),PG('p',F),Zp], 'Fin.eq_of_val_eq (certificate.trans '+Z+'.symm)',normalized('[inst : NeZero n] {p : Fin n}',AP('p',F)+' = '+f))
add('predAbove_zero_succ',['p','i','a'],[P(p,s(i),a),eq(p,0)],eq(a,i),['n','inst','i'],[f+'.val','i.val',value(AP(f,'i.succ')),PG(f,'i.succ'),Z],eqHost,normalized('[inst : NeZero n] {i : Fin n}',AP(f,'i.succ')+' = i'))
add('predAbove_zero_of_ne_zero',['p','i','a','b'],[P(p,i,a),eq(p,0),lt(0,i),eq(plus(b,1),i)],eq(a,b),['n','inst','i','h'],[f+'.val','i.val',value(AP(f,'i')),value(CP('i',pos)),PG(f,'i'),Z,pos,CG('i',pos)],eqHost,normalized('[inst : NeZero n] {i : Fin (n+1)} (h : i ≠ '+F+')',AP(f,'i')+' = '+CP('i',pos)))
add('pred_last',['n','a'],[eq(plus(a,1),s(n))],eq(a,n),['n','h'],['n',value(CP('(Fin.last (n+1))','(Nat.zero_lt_succ n)')),CG('(Fin.last (n+1))','(Nat.zero_lt_succ n)')],eqHost,normalized('(h : Fin.last (n+1) ≠ '+ '(⟨0%(n+2), Nat.mod_lt 0 (Nat.zero_lt_succ (n+1))⟩ : Fin (n+2))'+')',CP('(Fin.last (n+1))','(Nat.zero_lt_succ n)')+' = Fin.last n'))
save('.work/fin-gcd6/plans-pred-zero.json',pretty(rows));console.log('planned',rows.length)
