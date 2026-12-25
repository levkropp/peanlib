import {readFileSync} from 'node:fs'
import {save,sha,line,json} from '../../tools/environment.mjs'
const base='C:/Users/Med/peanlib/survey/',R='Peanlib.RatCoreBridge.',P='Peanlib.RatProductBridge.',A='Peanlib.RatAdditionBridge.',D='Peanlib.RatDivisionBridge.',ND='Peanlib.NNRatDivisionSupport.',rows=[]
function add(name,dir,folder,nn,rat,extra){const b=base+dir+'/receipts/'+folder+'/',task=JSON.parse(readFileSync(b+'task.json')),full=JSON.parse(readFileSync(b+'proof.json'))[2],known=new Set(json('pa.json').map(x=>x[0])),proof=full[0]==='library'?['library',full[1].filter(x=>!known.has(x[0])),full[2]]:full;rows.push({name:'NNRat.'+name,task,proof,ast:task[1],id:'nnratop_'+sha(line(task)).slice(0,16),binders:['a','b'],args:[],host:'rfl',normalizedType:'∀ (a b : '+R+'NNQ), ('+nn+' Replay.arithmetic a b).val = '+rat+' Replay.arithmetic a.val b.val',ratCoreSupport:true,ratOrderSupport:true,ratNormSupport:true,ratProductSupport:true,...extra})}
add('coe_mul','rat-product','rat_product_cross_reduce',P+'nnmul',P+'rmul',{})
add('coe_div','rat-product','rat_product_cross_reduce',ND+'nndiv',D+'rdiv',{ratInvSupport:true,ratDivisionSupport:true})
add('coe_add','rat-addition','rat_add_den_gcd',A+'nnadd',A+'radd',{ratAddSupport:true})
save('.work/nnrat-complete/plans-operations.json',JSON.stringify(rows));console.log('planned',rows.length)

