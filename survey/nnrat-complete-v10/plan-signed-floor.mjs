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
const r=v(2),b=v(1),g=v(0),rb=lt(r,b),gp=lt(0,g),sf=wrap(3,[rb,gp],lt(mul(r,g),mul(b,g))),sp=['gen',['gen',['gen',['intro',['intro',['mp',le(g,g),['mp',gp,['mp',rb,['use','rp_mul_lt_mul',r,b,g,g],'hyp'],'hyp'],['use','le_refl',g]]]]]]]
const p=v(3),n=v(2),rr=v(1),d=v(0),rh=lt(rr,d),goal=lt(plus(plus(rr,p),plus(n,0)),plus(plus(0,n),plus(p,d))),bf=wrap(4,[rh],goal),bp=['gen',['gen',['gen',['gen',['intro',lin([rh],goal)]]]]]
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_div'),fl=json('.work/nnrat-complete/plans-floor.json')[0],full=old.proof,task=['pa',and(old.task[1],and(fl.task[1],and(sf,bf))),'?'],proof=['library',full[1],['both',full[2],['both',fl.proof,['both',sp,bp]]]],R='Peanlib.RatCoreBridge.',D='Peanlib.RatDivisionBridge.',C='Peanlib.NNRatCeilSupport.',F='Peanlib.RatFloorSupport.',rows=[]
function addrow(name,b,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratfloor_'+sha(line(task)).slice(0,16),ratAddSupport:true,ratIntQuot:true,ratCeilSupport:true,ratFloorSupport:true,binders:b,args:[],normalizedType:ty,host})}
addrow("floor_def'",['q'],'\u2200 {q : Rat}, Rat.floor q=Int.ediv q.num (Int.ofNat q.den)',F+'floorDef certificate.2.1 q')
addrow("ceil_def'",['q'],'\u2200 q : Rat, '+C+'rceil q=Int.neg (Int.ediv (Int.neg q.num) (Int.ofNat q.den))',F+'ceilDef certificate.2.1 q')
const div=(a,b)=>'('+D+'rdiv Replay.arithmetic.1 ('+R+'rint '+a+') ('+R+'rnat '+b+'))'
for(const k of ['int','nat']){
 const n=k==='int'?'n':'(Int.ofNat n)',T=k==='int'?'Int':'Nat'
 addrow('floor_'+k+'Cast_div_natCast',['n','d'],'\u2200 (n : '+T+') (d : Nat), Rat.floor '+div(n,'d')+'=Int.ediv '+n+' (Int.ofNat d)',F+'floorDiv certificate.1 certificate.2.1 certificate.2.2.1 '+n+' d')
 addrow('ceil_'+k+'Cast_div_natCast',['n','d'],'\u2200 (n : '+T+') (d : Nat), '+C+'rceil '+div(n,'d')+'=Int.neg (Int.ediv (Int.neg '+n+') (Int.ofNat d))',F+'ceilDiv certificate.1 certificate.2.1 certificate.2.2.1 '+n+' d')
}
addrow('natFloor_natCast_div_natCast',['n','d'],'\u2200 (n d : Nat), (Rat.floor '+div('(Int.ofNat n)','d')+').toNat=Nat.div n d','congrArg Int.toNat ('+F+'floorDiv certificate.1 certificate.2.1 certificate.2.2.1 (Int.ofNat n) d)')
addrow('num_lt_succ_floor_mul_den',['q'],'\u2200 q : Rat, Int.lt q.num (Int.mul (Int.add (Rat.floor q) 1) (Int.ofNat q.den))',F+'floorUpper certificate.2.1 certificate.2.2.2 q')
save('.work/nnrat-complete/plans-signed-floor.json',JSON.stringify(rows))