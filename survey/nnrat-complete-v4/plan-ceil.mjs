import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-floor.json')[0],R='Peanlib.RatCoreBridge.',C='Peanlib.NNRatCeilSupport.',f=C+'rceil q.val',e=C+'ceilRealize certificate q',rows=[
 {...old,name:'NNRat.ceil_coe',args:[],ratCeilSupport:true,normalizedType:'∀ (q : '+R+'NNQ), ('+f+').toNat = ('+f+').toNat',host:'(congrArg Int.toNat ('+e+')).trans (congrArg Int.toNat ('+e+')).symm'},
 {...old,name:'NNRat.coe_ceil',args:[],ratCeilSupport:true,normalizedType:'∀ (q : '+R+'NNQ), Int.ofNat ('+f+').toNat = '+f,host:'(congrArg Int.ofNat (congrArg Int.toNat ('+e+'))).trans ('+e+').symm'}
]
save('.work/nnrat-complete/plans-ceil.json',JSON.stringify(rows))
