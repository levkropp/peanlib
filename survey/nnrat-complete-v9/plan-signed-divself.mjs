import {json,save,sha,line} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-signed-divcast.json')[0],R='Peanlib.RatCoreBridge.',D='Peanlib.RatDivisionBridge.',Q='Peanlib.RatIntQuotSupport.',S='Peanlib.RatSignedNormalizeBridge.',rows=[]
rows.push({...old,name:'Rat.intCast_div_self',binders:['n'],args:[],normalizedType:'\u2200 n : Int, '+R+'rint (Int.ediv n n)='+D+'rdiv Replay.arithmetic ('+R+'rint n) ('+R+'rint n)',host:Q+'castDivExact certificate n n \u27e81,('+S+'intMulOne n).symm\u27e9'})
rows.push({...old,name:'Rat.natCast_div_self',binders:['n'],args:[],normalizedType:'\u2200 n : Nat, '+R+'rnat (Nat.div n n)='+D+'rdiv Replay.arithmetic ('+R+'rnat n) ('+R+'rnat n)',host:Q+'castNatDivExact certificate n n \u27e81,(Nat.mul_one n).symm\u27e9'})
const f=['all',['imp',['=',['v',0],1],['=',['v',0],1]]],task=['pa',f,'?']
rows.push({name:'Rat.canLift',task,proof:['gen',['intro','hyp']],ast:f,id:'ratcanlift_'+sha(line(task)).slice(0,16),ratCoreSupport:true,binders:[],args:[],normalizedType:'CanLift Rat Int '+R+'rint (fun q : Rat => q.den=1)',host:'\u27e8fun q h => \u27e8q.num,'+R+'ratFields rfl (certificate q.den h).symm\u27e9\u27e9'})
save('.work/nnrat-complete/plans-signed-divself.json',JSON.stringify(rows))
