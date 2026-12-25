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

const p=V('p'),i=V('i'),a=V('a'),b=V('b'),c=V('c'),d=V('d'),e=V('e'),n=V('n')
const P=(p,i,a)=>and(imp(lt(p,i),eq(plus(a,1),i)),imp(le(i,p),eq(a,i)))
const N='Peanlib.FinAboveSupport.',AP=(p,i)=>'('+N+'predAboveClean '+p+' '+i+')',PG=(p,i)=>'('+N+'predAboveGraph '+p+' '+i+')',SG=(p,i)=>'('+N+'aboveGraph '+p+' '+i+')',SA=(p,i)=>'('+p+'.succAbove '+i+')',CP=(x,h)=>'('+N+'predClean '+x+' '+h+')',CG=(x,h)=>'('+N+'predCleanGraph '+x+' '+h+')'
const val=x=>x+'.val',H='Fin.eq_of_val_eq certificate',norm=(head,tail)=>'∀ {n : Nat} '+head+', '+tail
const cast=(x,h)=>'('+x+'.castPred '+h+')',cleanCast=(x,h,m)=>'(⟨'+x+'.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ '+x+'.isLt) (fun e => '+h+' (Fin.eq_of_val_eq e))⟩ : Fin '+m+')'
const zero=m=>'(⟨0%('+m+'),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin ('+m+'))'
const hp=(x,h)=>'(Nat.pos_of_ne_zero (fun e => '+h+' (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))'
{
 const y=SA('y','x')
 add('castPred_succAbove',['p','i','a'],[G(p,i,a),lt(i,p)],eq(a,i),['n','x','y','h','h2'],['y.val','x.val',val(y),SG('y','x'),'h'],H,norm('(x : Fin n) (y : Fin (n+1)) (h : x.val<y.val) (h2 : '+y+' ≠ Fin.last n)',cleanCast(y,'h2','n')+' = x'))
 const x=cleanCast('a','ha','(n+1)'),y2=cleanCast('b','hb','n'),v=SA(x,y2),u=SA('a','b')
 add('castPred_succAbove_castPred',['p','i','a','b'],[G(p,i,a),G(p,i,b)],eq(b,a),['n','a','b','ha','hb','hk'],['a.val','b.val',val(u),val(v),SG('a','b'),SG(x,y2)],H,norm('{a : Fin (n+2)} {b : Fin (n+1)} (ha : a ≠ Fin.last (n+1)) (hb : b ≠ Fin.last n) (hk : '+u+' ≠ Fin.last (n+1))',v+' = '+cleanCast(u,'hk','(n+1)')))
}
for(const [name,raised]of [['castSucc_predAbove_castSucc',false],['succ_predAbove_succ',true]]){
 const x=AP('a','b'),lift=raised?'succ':'castSucc',pp='a.'+lift,ii='b.'+lift,y=AP(pp,ii)
 add(name,['p','i','a','b'],[P(p,i,a),P(raised?s(p):p,raised?s(i):i,b)],eq(b,raised?s(a):a),['n','a','b'],['a.val','b.val',val(x),val(y),PG('a','b'),PG(pp,ii)],H,norm('(a : Fin n) (b : Fin (n+1))',y+' = '+x+'.'+lift))
}
{
 const u=SA('y','x'),p0=hp(u,'h2'),d0=CP(u,p0)
 add('pred_succAbove',['p','i','a','b'],[G(p,i,a),le(p,i),eq(plus(b,1),a)],eq(b,i),['n','x','y','h','h2'],['y.val','x.val',val(u),val(d0),SG('y','x'),'h',CG(u,p0)],H,norm('(x : Fin n) (y : Fin (n+1)) (h : y.val ≤ x.val) (h2 : '+u+' ≠ '+zero('n+1')+')',d0+' = x'))
 const ua=CP('a',hp('a','ha')),ub=CP('b',hp('b','hb')),u2=SA('a','b'),ur=CP(u2,hp(u2,'hk')),s2=SA(ua,ub)
 add('pred_succAbove_pred',['p','i','a','b','c','d','e'],[eq(s(a),p),eq(s(b),i),G(p,i,c),eq(s(d),c),G(a,b,e)],eq(e,d),['n','a','b','ha','hb','hk'],['a.val','b.val',val(ua),val(ub),val(u2),val(ur),val(s2),CG('a',hp('a','ha')),CG('b',hp('b','hb')),SG('a','b'),CG(u2,hp(u2,'hk')),SG(ua,ub)],H,norm('{a : Fin (n+2)} {b : Fin (n+1)} (ha : a ≠ '+zero('n+2')+') (hb : b ≠ '+zero('n+1')+') (hk : '+u2+' ≠ '+zero('n+2')+')',s2+' = '+ur))
}
for(const [name,relation,kind]of [['succAbove_castPred_of_le','le','le'],['succAbove_castPred_of_lt','lt','lt'],['succAbove_castPred_self','self','self']]){
 const self=kind==='self',x=self?'p':'i',h=kind==='lt'?null:self?'h':'hi',c0=kind==='lt'?'(⟨i.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n)':cleanCast(x,h,'n'),u=SA('p',c0),rel=kind==='lt'?lt(i,p):le(p,i),args=self?['p.val',val(u),SG('p',c0)]:['p.val','i.val',val(u),SG('p',c0),'h']
 add(name,self?['p','a']:['p','i','a'],self?[G(p,p,a)]:[G(p,i,a),rel],eq(a,kind==='lt'?i:s(self?p:i)),self?['n','p','h']:kind==='lt'?['n','p','i','h']:['n','p','i','h','hi'],args,H,norm(self?'(p : Fin (n+1)) (h : p ≠ Fin.last n)':kind==='lt'?'(p i : Fin (n+1)) (h : i.val < p.val)':'(p i : Fin (n+1)) (h : p.val ≤ i.val) (hi : i ≠ Fin.last n)',u+' = '+(kind==='lt'?'i':c0+'.succ')))
}
for(const [name,kind]of [['succAbove_pred_of_le','le'],['succAbove_pred_of_lt','lt'],['succAbove_pred_self','self']]){
 const self=kind==='self',x=self?'p':'i',hpos=kind==='lt'?'(Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)':hp(x,self?'h':'hi'),c0=CP(x,hpos),u=SA('p',c0)
 add(name,self?['p','a','b']:['p','i','a','b'],self?[eq(s(a),p),G(p,a,b)]:[eq(s(a),i),G(p,a,b),kind==='lt'?lt(p,i):le(i,p)],eq(b,kind==='lt'?i:a),self?['n','p','h']:kind==='lt'?['n','p','i','h']:['n','p','i','h','hi'],self?['p.val',val(c0),val(u),CG(x,hpos),SG('p',c0)]:['p.val','i.val',val(c0),val(u),CG(x,hpos),SG('p',c0),'h'],H,norm(self?'(p : Fin (n+1)) (h : p ≠ '+zero('n+1')+')':kind==='lt'?'(p i : Fin (n+1)) (h : p.val < i.val)':'(p i : Fin (n+1)) (h : i.val ≤ p.val) (hi : i ≠ '+zero('n+1')+')',u+' = '+(kind==='lt'?'i':c0+'.castSucc')))
}
{
 const zz='(⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)',u=AP(zz,'j'),h=hp('j','h')
 add('succ_predAbove_zero',['p','i','a'],[P(p,i,a),eq(p,0),lt(0,i)],eq(s(a),i),['n','inst','j','h'],[val(zz),'j.val',val(u),PG(zz,'j'),'(Nat.zero_mod n)',h],H,norm('[inst : NeZero n] {j : Fin (n+1)} (h : j ≠ '+zero('n+1')+')',u+'.succ = j'))
}
save('.work/fin-gcd6/plans-holes-composed.json',JSON.stringify(rows));console.log('planned',rows.length)


