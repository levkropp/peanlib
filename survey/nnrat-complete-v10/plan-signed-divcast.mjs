import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_div'),R='Peanlib.RatCoreBridge.',D='Peanlib.RatDivisionBridge.',Q='Peanlib.RatIntQuotSupport.',rows=[]
rows.push({...old,name:'Rat.intCast_div',ratIntQuot:true,binders:['a','b','h'],args:[],normalizedType:'\u2200 (a b : Int), b \u2223 a \u2192 '+R+'rint (Int.ediv a b)='+D+'rdiv Replay.arithmetic ('+R+'rint a) ('+R+'rint b)',host:Q+'castDivExact certificate a b h'})
rows.push({...old,name:'Rat.natCast_div',ratIntQuot:true,binders:['a','b','h'],args:[],normalizedType:'\u2200 (a b : Nat), b \u2223 a \u2192 '+R+'rnat (Nat.div a b)='+D+'rdiv Replay.arithmetic ('+R+'rnat a) ('+R+'rnat b)',host:Q+'castNatDivExact certificate a b h'})
save('.work/nnrat-complete/plans-signed-divcast.json',JSON.stringify(rows))
