import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-signed-lift-mul.json')[0],R='Peanlib.RatCoreBridge.',D='Peanlib.RatDivisionBridge.',L='Peanlib.NNRatLiftSupport.',I='Peanlib.NNRatInverseSupport.',N='Peanlib.NNRatDivisionSupport.',S='Peanlib.RatToNNInvSupport.',rows=[]
rows.push({...old,name:'Rat.toNNRat_inv',ratToNNInv:true,binders:['q'],args:[],normalizedType:'\u2200 q : Rat, '+L+'nnTo ('+R+'rinv q)='+I+'nninv ('+L+'nnTo q)',host:S+'liftInv certificate.2.1 q'})
for(const [name,a] of [['toNNRat_div','p'],["toNNRat_div'",'q']]){
 rows.push({...old,name:'Rat.'+name,ratToNNInv:true,binders:['p','q','h'],args:[],normalizedType:'\u2200 {p q : Rat}, '+R+'rle '+R+'rzero '+a+' \u2192 '+L+'nnTo ('+D+'rdiv Replay.arithmetic.1 p q)='+N+'nndiv Replay.arithmetic.1 ('+L+'nnTo p) ('+L+'nnTo q)',host:S+(a==='p'?'liftDiv':"liftDiv'")+' certificate.1 certificate.2.1 certificate.2.2 p q h'})
}
save('.work/nnrat-complete/plans-signed-lift-inv.json',JSON.stringify(rows))
