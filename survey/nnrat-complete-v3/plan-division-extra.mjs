import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-operations.json').find(p=>p.name==='NNRat.coe_div'),R='Peanlib.RatCoreBridge.',N='Peanlib.RatNormalizeBridge.',D='Peanlib.RatDivisionBridge.',S='Peanlib.RatSignedNormalizeBridge.',E='Peanlib.NNRatDivisionExtras.',ND='Peanlib.NNRatDivisionSupport.',Q=R+'NNQ',nn=R+'nnNat',num=R+'nnnum',den=R+'nnden'
const rows=[]
const add=(name,binders,normalizedType,host)=>rows.push({...old,name:'NNRat.'+name,binders,normalizedType,host,ratDivisionExtra:true})
const div=(a,b)=>ND+'nndiv Replay.arithmetic ('+nn+' '+a+') ('+nn+' '+b+')'
add('divNat_eq_div',['a','b'],'∀ (a b : Nat), '+N+'nnDivNat a b = '+div('a','b'),'Subtype.ext (('+D+'rdivInt certificate (Int.ofNat a) (Int.ofNat b)).trans ('+E+'normSignedNat a b)).symm')
add('num_div_den',['q'],'∀ (q : '+Q+'), '+div('('+num+' q)','('+den+' q)')+' = q','Subtype.ext ((('+D+'rdivInt certificate (Int.ofNat ('+num+' q)) (Int.ofNat ('+den+' q))).trans ('+E+'normSignedNat ('+num+' q) ('+den+' q))).trans ('+E+'normNatReduced q))')
const pnum='('+num+' p*'+den+' q)',pden='('+den+' p*'+num+' q)'
add('div_def',['p','q'],'∀ (p q : '+Q+'), '+ND+'nndiv Replay.arithmetic p q = '+N+'nnDivNat '+pnum+' '+pden,'by\n    apply Subtype.ext\n    have e1 := congrArg (fun z : Int => '+S+'divSigned (Int.mul z (Int.ofNat q.val.den)) (Int.mul (Int.ofNat p.val.den) q.val.num)) ('+R+'nnNumInt p).symm\n    have e2 := congrArg (fun z : Int => '+S+'divSigned (Int.ofNat '+pnum+') (Int.mul (Int.ofNat p.val.den) z)) ('+R+'nnNumInt q).symm\n    exact (('+D+'rdivFormula certificate p.val q.val).trans (e1.trans e2)).trans ('+E+'normSignedNat '+pnum+' '+pden+')')
save('.work/nnrat-complete/plans-division-extra.json',JSON.stringify(rows))

