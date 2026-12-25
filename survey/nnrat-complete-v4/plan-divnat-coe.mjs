import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-division-extra.json')[0],R='Peanlib.RatCoreBridge.',N='Peanlib.RatNormalizeBridge.',D='Peanlib.RatDivisionBridge.',S='Peanlib.RatSignedNormalizeBridge.',E='Peanlib.NNRatDivisionExtras.',Q=R+'NNQ',rows=[]
const eqProof='let e := '+D+'rdivInt certificate (Int.ofNat n) (Int.ofNat d); ((e.trans ('+E+'normSignedNat n d)).symm).trans e'
rows.push({...old,name:'NNRat.coe_divNat',binders:['n','d'],host:eqProof,normalizedType:'∀ (n d : Nat), ('+N+'nnDivNat n d).val = '+S+'divSigned (Int.ofNat n) (Int.ofNat d)'})
rows.push({...old,name:'NNRat.mk_divInt',binders:['n','d'],host:'Subtype.ext ('+eqProof+').symm',normalizedType:'∀ (n d : Nat), (⟨'+S+'divSigned (Int.ofNat n) (Int.ofNat d), (Eq.mp (congrArg ('+R+'rle '+R+'rzero) ('+E+'normSignedNat n d).symm) ('+N+'normNonneg n d))⟩ : '+Q+') = '+N+'nnDivNat n d'})
save('.work/nnrat-complete/plans-divnat-coe.json',JSON.stringify(rows))

