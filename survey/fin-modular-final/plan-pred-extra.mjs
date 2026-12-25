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
 name='Fin.'+name;if(!cands.has(name)||!['Fin.predAbove_last_of_ne_last','Fin.succAbove_predAbove','Fin.succ_succAbove_predAbove'].includes(name))return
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
for(const [name,guard,typ,hpos]of [['predAbove_of_castSucc_lt',lt(p,i),'p.val < i.val',bound],['predAbove_of_succ_le',le(s(p),i),'Nat.succ p.val ≤ i.val',bound]]){
 add(name,['p','i','a','b'],[P(p,i,a),eq(plus(b,1),i),guard],eq(a,b),bind,['p.val','i.val',value(AP('p','i')),value(CP('i',hpos)),PG('p','i'),CG('i',hpos),'h'],eqHost,normalized('(p : Fin n) (i : Fin (n+1)) (h : '+typ+')',AP('p','i')+' = '+CP('i',hpos)))
}
for(const [name,guard,typ,hle]of [['predAbove_of_le_castSucc',le(i,p),'i.val ≤ p.val','h'],['predAbove_of_lt_succ',lt(i,s(p)),'i.val < Nat.succ p.val','(Nat.le_of_lt_succ h)']]){
 add(name,['p','i','a'],[P(p,i,a),guard],eq(a,i),bind,[...defaultArgs,'h'],eqHost,normalized('(p : Fin n) (i : Fin (n+1)) (h : '+typ+')',AP('p','i')+' = (⟨i.val,Nat.lt_of_le_of_lt '+hle+' p.isLt⟩ : Fin n)'))
}
for(const [name,guard,target,typ,raised]of [['predAbove_succ_of_le',le(p,i),i,'p.val ≤ i.val',true],['predAbove_castSucc_of_le',le(i,p),i,'i.val ≤ p.val',false],['predAbove_succ_of_lt',lt(i,p),s(i),'i.val < p.val',true]]){
 const lift=raised?'i.succ':'i.castSucc',dest=target===i?'i':'(⟨Nat.succ i.val,Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) p.isLt⟩ : Fin n)'
 // For the succ of lt branch, i+1 ≤ p < n.
 add(name,['p','i','a'],[P(p,raised?s(i):i,a),guard],eq(a,target),bind,['p.val','i.val',value(AP('p',lift)),PG('p',lift),'h'],eqHost,normalized('(p i : Fin n) (h : '+typ+')',AP('p',lift)+' = '+dest))
}
for(const [name,raised]of [['predAbove_succ_self',true],['predAbove_castSucc_self',false]]){
 const lift=raised?'p.succ':'p.castSucc'
 add(name,['p','a'],[P(p,raised?s(p):p,a)],eq(a,p),['n','p'],['p.val',value(AP('p',lift)),PG('p',lift)],eqHost,normalized('(p : Fin n)',AP('p',lift)+' = p'))
}
{
 const lift='i.castSucc',hp=bound
 add('predAbove_castSucc_of_lt',['p','i','a','b'],[P(p,i,a),eq(plus(b,1),i),lt(p,i)],eq(a,b),bind,['p.val','i.val',value(AP('p',lift)),value(CP(lift,hp)),PG('p',lift),CG(lift,hp),'h'],eqHost,normalized('(p i : Fin n) (h : p.val < i.val)',AP('p',lift)+' = '+CP(lift,hp)))
}
{
 const pivot='(⟨p.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n)',hp=bound
 add('predAbove_castPred_of_lt',['p','i','a','b'],[P(p,i,a),eq(plus(b,1),i),lt(p,i)],eq(a,b),bind,['p.val','i.val',value(AP(pivot,'i')),value(CP('i',hp)),PG(pivot,'i'),CG('i',hp),'h'],eqHost,normalized('(p i : Fin (n+1)) (h : p.val < i.val)',AP(pivot,'i')+' = '+CP('i',hp)))
}
{
 const pivot='(p.castPred hp)'
 add('predAbove_castPred_of_le',['p','i','a'],[P(p,i,a),le(i,p)],eq(a,i),['n','p','i','h','hp'],['p.val','i.val',value(AP(pivot,'i')),PG(pivot,'i'),'h'],eqHost,normalized('(p i : Fin (n+1)) (h : i.val ≤ p.val) (hp : p ≠ Fin.last n)',AP(pivot,'i')+' = (⟨i.val,Nat.lt_of_le_of_lt h '+pivot+'.isLt⟩ : Fin n)'))
 add('predAbove_castPred_self',['p','a'],[P(p,p,a)],eq(a,p),['n','p','hp'],['p.val',value(AP(pivot,'p')),PG(pivot,'p')],eqHost,normalized('(p : Fin (n+1)) (hp : p ≠ Fin.last n)',AP(pivot,'p')+' = '+pivot))
}
{
 const pivot='(Fin.last n)'
 add('predAbove_last_castSucc',['n','i','a'],[P(n,i,a),lt(i,s(n))],eq(a,i),['n','i'],['n','i.val',value(AP(pivot,'i.castSucc')),PG(pivot,'i.castSucc'),'i.isLt'],eqHost,normalized('{i : Fin (n+1)}',AP(pivot,'i.castSucc')+' = i'))
 add('predAbove_last_of_ne_last',['n','i','a'],[P(n,i,a),lt(i,s(s(n))),not(eq(i,s(n)))],eq(a,i),['n','i','hi'],['n','i.val',value(AP(pivot,'i')),PG(pivot,'i'),'i.isLt','(fun e => hi (Fin.eq_of_val_eq e))'],eqHost,normalized('{i : Fin (n+2)} (hi : i ≠ Fin.last (n+1))',AP(pivot,'i')+' = i.castPred hi'))
 add('predAbove_right_last',['n','p','a'],[P(p,s(n),a),lt(p,s(n))],eq(a,n),['n','p'],['n','p.val',value(AP('p','(Fin.last (n+1))')),PG('p','(Fin.last (n+1))'),'p.isLt'],eqHost,normalized('{p : Fin (n+1)}',AP('p','(Fin.last (n+1))')+' = Fin.last n'))
}
{
 const c1=AP('p','i'),c2=AP('q','j')
 add('predAbove_le_predAbove',['p','q','i','j','a','b'],[P(p,i,a),P(q,j,b),le(p,q),le(i,j)],le(a,b),['n','p','q','h','i','j','hij'],['p.val','q.val','i.val','j.val',value(c1),value(c2),PG('p','i'),PG('q','j'),'h','hij'],'certificate',normalized('{p q : Fin n} (h : p.val ≤ q.val) {i j : Fin (n+1)} (hij : i.val ≤ j.val)',value(c1)+' ≤ '+value(c2)))
 const c3=AP('q','i')
 add('predAbove_left_monotone',['p','q','i','a','b'],[P(p,i,a),P(q,i,b),le(p,q)],le(a,b),['n','i','p','q','h'],['p.val','q.val','i.val',value(c1),value(c3),PG('p','i'),PG('q','i'),'h'],'certificate',normalized('(i : Fin (n+1)) {p q : Fin n} (h : p.val ≤ q.val)',value(c1)+' ≤ '+value(c3)))
 const c4=AP('p','j')
 add('predAbove_right_monotone',['p','i','j','a','b'],[P(p,i,a),P(p,j,b),le(i,j)],le(a,b),['n','p','i','j','h'],['p.val','i.val','j.val',value(c1),value(c4),PG('p','i'),PG('p','j'),'h'],'certificate',normalized('(p : Fin n) {i j : Fin (n+1)} (h : i.val ≤ j.val)',value(c1)+' ≤ '+value(c4)))
}
for(const [name,raised]of [['succAbove_predAbove',false],['succ_succAbove_predAbove',true]]){
 const pivot=raised?'p.succ':'p.castSucc',c=AP('p','i'),dest='('+pivot+'.succAbove '+c+')'
 add(name,['p','i','a','b'],[P(p,i,a),G(raised?s(p):p,a,b),not(eq(i,raised?s(p):p))],eq(b,i),['n','p','i','h'],['p.val','i.val',value(c),value(dest),PG('p','i'),'('+ns+'aboveGraph '+pivot+' '+c+')','(fun e => h (Fin.eq_of_val_eq e))'],eqHost,normalized('{p : Fin n} {i : Fin (n+1)} (h : i ≠ '+pivot+')',dest+' = i'))
}
{
 const hpos='('+H+' p hp)',pivot=CP('p',hpos),h='(Nat.lt_of_le_of_lt (Nat.zero_le p.val) (Nat.lt_of_lt_of_le '+hpos+' h))'
 // use explicit positive i bound (hpos ≤ i) instead of raw Fin pred.
 const ipos='(Nat.lt_of_lt_of_le '+hpos+' h)',d=CP('i',ipos)
 const zero='(⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1))'
 add('predAbove_pred_of_le',['p','i','q','a','b'],[eq(plus(q,1),p),P(q,i,a),eq(plus(b,1),i),le(p,i)],eq(a,b),['n','p','i','h','hp'],['p.val','i.val',value(pivot),value(AP(pivot,'i')),value(d),CG('p',hpos),PG(pivot,'i'),CG('i',ipos),'h'],eqHost,normalized('(p i : Fin (n+1)) (h : p.val ≤ i.val) (hp : p ≠ '+zero+')',AP(pivot,'i')+' = '+d))
 add('predAbove_pred_self',['p','q','a'],[eq(plus(q,1),p),P(q,p,a)],eq(a,q),['n','p','hp'],['p.val',value(pivot),value(AP(pivot,'p')),CG('p',hpos),PG(pivot,'p')],eqHost,normalized('(p : Fin (n+1)) (hp : p ≠ '+zero+')',AP(pivot,'p')+' = '+pivot))
 const hpos2='(Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)',pivot2=CP('p',hpos2)
 add('predAbove_pred_of_lt',['p','i','q','a'],[eq(plus(q,1),p),P(q,i,a),lt(i,p)],eq(a,i),bind,['p.val','i.val',value(pivot2),value(AP(pivot2,'i')),CG('p',hpos2),PG(pivot2,'i'),'h'],eqHost,normalized('(p i : Fin (n+1)) (h : i.val < p.val)',AP(pivot2,'i')+' = (⟨i.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n)'))
}
save('.work/fin-gcd6/plans-pred-extra.json',pretty(rows));console.log('planned',rows.length,'predAbove sources',new Set(rows.map(r=>r.id)).size,'PA tasks')
