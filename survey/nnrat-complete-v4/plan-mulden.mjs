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
const n=v(4),d=v(3),g=v(2),p=v(1),q=v(0),nd=mul(n,d),dvd=(a,b)=>['ex',eq(mul(shift(a),v(0)),shift(b))],Grel=(a,b,g)=>and(dvd(g,a),and(dvd(g,b),['all',imp(dvd(v(0),shift(a)),imp(dvd(v(0),shift(b)),dvd(v(0),shift(g))))]))
const G0=Grel(nd,d,g),alt=Grel(nd,d,d),dp=lt(0,d),h1=eq(mul(g,p),nd),h2=eq(mul(g,q),d),gd=eq(g,d)
const altP=['both',['witness',n,'ring'],['both',['witness',1,'ring'],['gen',['intro',['intro','hyp']]]]]
const gcdP=['have',alt,altP,['mp',alt,['mp',G0,['use','gcd_unique',nd,d,g,d],'hyp'],'hyp']]
const eqP=eq(mul(p,d),mul(n,d)),eqQ=eq(mul(q,d),mul(1,d))
const congr=(a,x,y)=>['congr',mul(v(0),shift(a)),x,y,['symm','hyp']]
const pP=['trans',mul(d,p),'ring',['trans',mul(g,p),congr(p,d,g),'hyp']]
const qP=['trans',mul(d,q),'ring',['trans',mul(g,q),congr(q,d,g),['trans',d,'hyp','ring']]]
function cancel(a,b,eq0,proof0){
 const ab=lt(a,b),ba=lt(b,a),ale=le(a,b),ble=le(b,a),ma=mul(a,d),mb=mul(b,d)
 function strict(x,y,h){return ['mp',le(d,d),['mp',dp,['mp',h,['use','rp_mul_lt_mul',x,y,d,d],'hyp'],'hyp'],['use','le_refl',d]]}
 const notBA=['intro',['have',lt(mb,ma),strict(b,a,ba),lin([eq0,lt(mb,ma)],'bot')]],notAB=['intro',['have',lt(ma,mb),strict(a,b,ab),lin([eq0,lt(ma,mb)],'bot')]]
 return ['have',eq0,proof0,['have',ale,['mp',not(ba),['use','rp_not_lt',b,a],notBA],['have',ble,['mp',not(ab),['use','rp_not_lt',a,b],notAB],lin([ale,ble],eq(a,b))]]]
}
const pCancel=cancel(p,n,eqP,pP),qCancel=cancel(q,1,eqQ,qP)
const hs=[G0,dp,h1,h2],f=wrap(5,hs,and(eq(p,n),eq(q,1)));let p2=['have',gd,gcdP,['both',pCancel,qCancel]];for(const _ of hs)p2=['intro',p2];for(let i=0;i<5;i++)p2=['gen',p2]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_mul'),full=old.proof,task=['pa',and(old.task[1],f),'?'],proof=['library',full[1],['both',full[2],p2]],id='nnratmulden_'+sha(line(task)).slice(0,16)
const R='Peanlib.RatCoreBridge.',N='Peanlib.RatNormalizeBridge.',P='Peanlib.RatProductBridge.',num=R+'nnnum',den=R+'nnden',nn=R+'nnNat',d0='('+den+' q)',n0='('+num+' q)',arg='('+nn+' '+d0+')',frac='('+N+'nnDivNat ('+n0+'*'+d0+') '+d0+')',h0='('+R+'denPos q.val)'
const hd='q.val.den_nz',a='('+N+'nnDivScale ('+n0+'*'+d0+') '+d0+' '+hd+')',graph='(Peanlib.SubgraphSupport.gcdGraph ('+n0+'*'+d0+') '+d0+')'
const rows=[]
for(const [name,rev]of [['mul_den_eq_num',false],['den_mul_eq_num',true]]){
 const left=rev?arg:'q',right=rev?'q':arg,out='('+P+'nnmul Replay.arithmetic.1 '+left+' '+right+')'
 const eqNorm=rev?'((congrArg (fun z => '+N+'nnDivNat z (1*'+d0+')) (Nat.mul_comm '+d0+' '+n0+')).trans (congrArg ('+N+'nnDivNat ('+n0+'*'+d0+')) (Nat.one_mul '+d0+')))':'(congrArg ('+N+'nnDivNat ('+n0+'*'+d0+')) (Nat.mul_one '+d0+'))'
 rows.push({...old,name:'NNRat.'+name,task,proof,ast:task[1],id,binders:['q'],args:[],normalizedType:'∀ (q : '+R+'NNQ), '+out+'='+nn+' '+n0,host:'by\n    have h := '+P+'nnProductNorm certificate.1 '+left+' '+right+'\n    have s := '+a+'\n    have z := certificate.2 '+n0+' '+d0+' (Nat.gcd ('+n0+'*'+d0+') '+d0+') ('+num+' '+frac+') ('+den+' '+frac+') '+graph+' '+h0+' s.2.1 s.2.2\n    exact (h.trans '+eqNorm+').trans ('+R+'nnFields z.1 z.2)'})
}
save('.work/nnrat-complete/plans-mulden.json',JSON.stringify(rows))

