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
const k=v(5),r=v(4),q=v(3),t=v(2),R=v(1),Q=v(0),r0=eq(r,0),q0=eq(q,0),rp=lt(0,r),qp=lt(0,q),rt=and(eq(R,k),eq(Q,t)),rs=and(eq(R,r),eq(Q,q)),AG=and(imp(r0,rt),imp(rp,rs)),P=and(imp(q0,eq(t,0)),imp(qp,eq(plus(t,1),q)))
function pos(x){const le0=le(x,0),zero=eq(x,0);return ['mp',not(le0),['use','rp_not_le',x,0],['intro',['mp',zero,'hyp',lin([le0],zero)]]]}
const goal=and(imp(r0,rt),imp(not(r0),rs)),pf=['both',['left',AG[2],'hyp'],['intro',['have',rp,pos(r),['mp',rp,['right',AG[1],'hyp'],'hyp']]]]
let proof=['intro',pf];for(let i=0;i<6;i++)proof=['gen',proof]
const task=['pa',wrap(6,[AG],goal),'?'],id='pnatmodgraph_'+sha(line(task)).slice(0,16),N='Peanlib.PNatAuxSupport.',mod='(m.val%k.val)',div='(m.val/k.val)',aux='(k.modDivAux '+mod+' '+div+')'
const args=['k.val',mod,div,div+'.pred',aux+'.1.val',aux+'.2','('+N+'auxGraph k '+mod+' '+div+')'],rows=[]
for(const [name,project]of [['mod_coe',1],['div_coe',2]])rows.push({name:'PNat.'+name,task,proof,ast:task[1],id,auxSupport:true,binders:['m','k'],args,host:'by\n    split\n    · rename_i h; exact (certificate.1 h).'+project+'\n    · rename_i h; exact (certificate.2 h).'+project})
const nb=not(and(r0,q0)),target=eq(plus(R,mul(k,Q)),plus(r,mul(k,q))),qne=not(q0),tq=eq(plus(t,1),q),kq=eq(mul(k,plus(t,1)),mul(k,q)),kt=eq(mul(k,plus(t,1)),plus(mul(k,t),k)),kd=eq(mul(k,Q),mul(k,t))
const zeroCase=['have',qne,['intro',['mp',and(r0,q0),'hyp',['both','hyp','hyp']]],['have',qp,pos(q),['have',tq,['mp',qp,['right',P[1],'hyp'],'hyp'],['have',rt,['mp',r0,['left',AG[2],'hyp'],'hyp'],['have',rt[1],['left',rt[2],'hyp'],['have',rt[2],['right',rt[1],'hyp'],['have',kq,['congr',mul(shift(k),v(0)),plus(t,1),q,'hyp'],['have',kt,'ring',['have',kd,['congr',mul(shift(k),v(0)),Q,t,'hyp'],lin([r0,rt[1],kq,kt,kd],target)]]]]]]]]]
const kb=eq(mul(k,Q),mul(k,q))
const posCase=['have',rp,pos(r),['have',rs,['mp',rp,['right',AG[1],'hyp'],'hyp'],['have',rs[1],['left',rs[2],'hyp'],['have',rs[2],['right',rs[1],'hyp'],['have',kb,['congr',mul(shift(k),v(0)),Q,q,'hyp'],lin([rs[1],kb],target)]]]]]
let p2=['dne',['intro',['mp',not(r0),['intro',['mp',target,'hyp',posCase]],['intro',['mp',target,'hyp',zeroCase]]]]]
for(let i=0;i<3;i++)p2=['intro',p2];for(let i=0;i<6;i++)p2=['gen',p2]
const t2=['pa',wrap(6,[AG,P,nb],target),'?']
rows.push({name:'PNat.modDivAux_spec',task:t2,proof:p2,ast:t2[1],id:'pnatmodaux_'+sha(line(t2)).slice(0,16),auxSupport:true,binders:['k','r','q','h'],args:['k.val','r','q','q.pred','(k.modDivAux r q).1.val','(k.modDivAux r q).2','('+N+'auxGraph k r q)','('+N+'predGraph q)','h'],host:'certificate'})
save('.work/pnat-complete/plans-mod.json',JSON.stringify(rows));console.log('planned',rows.length)
