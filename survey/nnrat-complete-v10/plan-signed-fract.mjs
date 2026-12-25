import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],GUnused=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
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
const [ap,an,tp,tn,rp,rn,d]=Array.from({length:7},(_,i)=>v(6-i)),eq0=eq(plus(rp,plus(an,tp)),plus(rn,plus(ap,tn))),lt0=lt(plus(ap,tn),plus(an,plus(tp,d))),g=lt(plus(rp,0),plus(rn,d)),f=wrap(7,[eq0,lt0],g);let pr=lin([eq0,lt0],g);for(let i=0;i<2;i++)pr=['intro',pr];for(let i=0;i<7;i++)pr=['gen',pr]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_add'),fl=json('.work/nnrat-complete/plans-signed-floor.json')[0],full=old.proof,fpr=fl.proof,seen=new Set(full[1].map(x=>x[0])),task=['pa',and(old.task[1],and(fl.task[1],f)),'?'],proof=['library',[...full[1],...fpr[1].filter(x=>!seen.has(x[0]))],['both',full[2],['both',fpr[2],pr]]],R='Peanlib.RatCoreBridge.',S='Peanlib.RatFractSupport.',rows=[]
function add(name,b,ty,host){rows.push({...fl,name:'Rat.'+name,task,proof,ast:task[1],id:'ratfract_'+sha(line(task)).slice(0,16),ratLiftSupport:true,ratSignedAbs:true,ratFractSupport:true,binders:b,args:[],normalizedType:ty,host})}
add('den_intFract',['q'],'\u2200 q : Rat, ('+S+'rfract Replay.arithmetic.1 q).den=q.den',S+'fractDen certificate.1 q')
add('fract_inv_num_lt_num_of_pos',['q','h'],'\u2200 {q : Rat}, '+R+'rlt '+R+'rzero q \u2192 Int.lt ('+S+'rfract Replay.arithmetic.1 ('+R+'rinv q)).num q.num',S+'fractInvNumLt certificate.1 certificate.2.1.2.1 certificate.2.1.2.2.2 certificate.2.2 q h')
save('.work/nnrat-complete/plans-signed-fract.json',JSON.stringify(rows))