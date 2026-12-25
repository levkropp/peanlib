import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',I='Peanlib.NNRatInverseSupport.',D='Peanlib.RatDivisionBridge.',ND='Peanlib.NNRatDivisionSupport.',Q=R+'NNQ',V=k=>['v',k],mul=(a,b)=>['*',a,b],add=(a,b)=>['+',a,b],le=(a,b)=>['le',a,b],f=['all',le(add(mul(0,V(0)),mul(0,1)),add(mul(0,V(0)),mul(0,1)))],g=['all',['all',le(add(mul(0,V(0)),mul(0,1)),add(mul(0,V(0)),mul(V(1),1)))]] // n,d
const pg=['gen',['gen',['leWitness',V(1),'ring']]] // use existing solver instead
const raw=linearScript(g).proof; if(!raw)throw Error('missing proof')
const old=json('.work/nnrat-complete/plans-operations.json').find(p=>p.name==='NNRat.coe_div')
const task1=['pa',g,'?'],r1={name:'Rat.inv_nonneg',task:task1,proof:raw,ast:g,id:'ratinvnonneg_'+sha(line(task1)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratInvSupport:true,binders:['a','h'],args:['('+R+'nnnum ('+I+'nninv (\u27e8a,h\u27e9 : '+Q+')))','('+R+'nnden ('+I+'nninv (\u27e8a,h\u27e9 : '+Q+')))'],host:'('+O+'nnLeRaw '+R+'nnzero ('+I+'nninv (\u27e8a,h\u27e9 : '+Q+'))).mpr certificate',normalizedType:'\u2200 {a : Rat}, '+R+'rle '+R+'rzero a \u2192 '+R+'rle '+R+'rzero ('+R+'rinv a)'}
const r2={...old,name:'Rat.div_nonneg',binders:['a','b','ha','hb'],args:[],host:'('+ND+'nndiv certificate (\u27e8a,ha\u27e9 : '+Q+') (\u27e8b,hb\u27e9 : '+Q+')).property',normalizedType:'\u2200 {a b : Rat}, '+R+'rle '+R+'rzero a \u2192 '+R+'rle '+R+'rzero b \u2192 '+R+'rle '+R+'rzero ('+D+'rdiv Replay.arithmetic a b)'}
save('.work/nnrat-complete/plans-signed-positive.json',JSON.stringify([r1,r2]))
