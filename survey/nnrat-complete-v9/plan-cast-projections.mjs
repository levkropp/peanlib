import {save,sha,line} from '../../tools/environment.mjs'
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',I='Peanis.Analysis.Difference.',N=R+'NNQ',v=i=>['v',i],eq=(a,b)=>['=',a,b],and=(a,b)=>['and',a,b],rows=[],wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g}
function add(name,f,proof,binders,args,type,host,order=false){const task=['pa',f,'?'];rows.push({name,task,proof,ast:f,id:'ratcastid_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:order,binders,args,normalizedType:type,host})}
const a=v(2),b=v(1),c=v(0),f=wrap(3,and(eq(a,a),and(eq(b,b),eq(c,c)))),p=['gen',['gen',['gen',['both','ring',['both','ring','ring']]]]]
add('Rat.cast_id',f,p,['q'],['('+O+'ipos q.num)','('+O+'ineg q.num)','q.den'],'\u2200 q : Rat, q=q',R+'ratFields (('+O+'decode q.num).symm.trans ((congrArg (fun x : Nat => '+I+'value x ('+O+'ineg q.num)) certificate.1).trans ((congrArg ('+I+'value ('+O+'ipos q.num)) certificate.2.1).trans ('+O+'decode q.num)))) certificate.2.2',true)
const f2=wrap(2,and(eq(v(1),v(1)),eq(v(0),v(0)))),p2=['gen',['gen',['both','ring','ring']]]
add('NNRat.cast_id',f2,p2,['q'],['('+R+'nnnum q)','('+R+'nnden q)'],'\u2200 q : '+N+', q=q',R+'nnFields certificate.1 certificate.2')
const f1=wrap(1,eq(v(0),v(0))),p1=['gen','ring'],nn='(\u27e8q,h\u27e9 : '+N+')'
add('NNRat.num_mk',f1,p1,['q','h'],['q.num.natAbs'],'\u2200 (q : Rat) (h : '+R+'rle '+R+'rzero q), '+R+'nnnum '+nn+'=q.num.natAbs','certificate')
add('NNRat.den_mk',f1,p1,['q','h'],['q.den'],'\u2200 (q : Rat) (h : '+R+'rle '+R+'rzero q), '+R+'nnden '+nn+'=q.den','certificate')
save('.work/nnrat-complete/plans-cast-projections.json',JSON.stringify(rows))
