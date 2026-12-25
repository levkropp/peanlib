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
const h0=[G(p,i,a)],args0=['p.val','i.val','(p.succAbove i).val',graph('p','i')]
const bind0=['n','p','i']
for(const [name,guard,target]of [['succAbove_of_castSucc_lt',lt(i,p),i],['succAbove_of_succ_le',le(s(i),p),i],['succAbove_of_le_castSucc',le(p,i),s(i)],['succAbove_of_lt_succ',lt(p,s(i)),s(i)]]){
 add(name,['p','i','a'],[...h0,guard],eq(a,target),[...bind0,'h'],[...args0,'h'],eqHost)
}
for(const [name,guard,target,raised]of [['succAbove_succ_of_lt',lt(p,i),s(i),true],['succAbove_succ_of_le',le(i,p),i,true],['succAbove_castSucc_of_lt',lt(i,p),i,false],['succAbove_castSucc_of_le',le(p,i),s(i),false]]){
 const lift=raised?'p.succ':'p.castSucc'
 add(name,['p','i','a'],[G(raised?s(p):p,i,a),guard],eq(a,target),[...bind0,'h'],['p.val','i.val','('+lift+'.succAbove i).val',graph(lift,'i'),'h'],eqHost)
}
for(const [name,raised,target]of [['succAbove_succ_self',true,i],['succAbove_castSucc_self',false,s(i)]]){
 const lift=raised?'i.succ':'i.castSucc'
 add(name,['i','a'],[G(raised?s(i):i,i,a)],eq(a,target),['n','i'],['i.val','('+lift+'.succAbove i).val',graph(lift,'i')],eqHost)
}
add('succAbove_ne',['p','i','a'],h0,not(eq(a,p)),bind0,args0,'fun h => certificate (congrArg Fin.val h)')
add('ne_succAbove',['p','i','a'],h0,not(eq(p,a)),bind0,args0,'fun h => certificate (congrArg Fin.val h)')
const args2=['p.val','i.val','j.val','(p.succAbove i).val','(p.succAbove j).val',graph('p','i'),graph('p','j')],h2=[G(p,i,a),G(p,j,b)]
add('succAbove_right_injective',['p','i','j','a','b'],[...h2,eq(a,b)],eq(i,j),['n','p','i','j','h'],[...args2,'(congrArg Fin.val h)'],eqHost)
add('succAbove_right_inj',['p','i','j','a','b'],h2,iff(eq(a,b),eq(i,j)),['n','p','i','j'],args2,'Iff.intro (fun h => Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val h))) (fun h => Fin.eq_of_val_eq (certificate.mpr (congrArg Fin.val h)))')
for(const [name,a1,b1,nt]of [['succAbove_lt_iff_castSucc_lt',lt(a,p),lt(i,p),'(p.succAbove i).val < p.val ↔ i.val < p.val'],['succAbove_lt_iff_succ_le',lt(a,p),le(s(i),p),'(p.succAbove i).val < p.val ↔ Nat.succ i.val ≤ p.val'],['lt_succAbove_iff_le_castSucc',lt(p,a),le(p,i),'p.val < (p.succAbove i).val ↔ p.val ≤ i.val'],['lt_succAbove_iff_lt_castSucc',lt(p,a),lt(p,s(i)),'p.val < (p.succAbove i).val ↔ p.val < Nat.succ i.val']]){
 add(name,['p','i','a'],h0,iff(a1,b1),bind0,args0,'certificate','∀ {n : Nat} (p : Fin (n+1)) (i : Fin n), '+nt)
}
add('strictMono_succAbove',['p','i','j','a','b'],[...h2,lt(i,j)],lt(a,b),['n','p','i','j','h'],[...args2,'h'],'certificate','∀ {n : Nat} (p : Fin (n+1)) {i j : Fin n}, i.val < j.val → (p.succAbove i).val < (p.succAbove j).val')
add('castSucc_succAbove_castSucc',['p','i','a','b'],[G(p,i,a),G(p,i,b)],eq(b,a),bind0,['p.val','i.val','(p.succAbove i).val','(p.castSucc.succAbove i.castSucc).val',graph('p','i'),graph('p.castSucc','i.castSucc')],eqHost)
add('succ_succAbove_succ',['p','i','a','b'],[G(p,i,a),G(s(p),s(i),b)],eq(b,s(a)),bind0,['p.val','i.val','(p.succAbove i).val','(p.succ.succAbove i.succ).val',graph('p','i'),graph('p.succ','i.succ')],eqHost)
add('succAbove_last_apply',['n','i','a'],[G(n,i,a),lt(i,n)],eq(a,i),['n','i'],['n','i.val','((Fin.last n).succAbove i).val',graph('(Fin.last n)','i'),'i.isLt'],eqHost)
save('.work/fin-gcd6/plans-above.json',pretty(rows));console.log('planned',rows.length,'sources',new Set(rows.map(r=>r.id)).size,'tasks')
