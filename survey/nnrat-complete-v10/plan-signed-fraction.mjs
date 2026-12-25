import {json,save,sha,line} from '../../tools/environment.mjs'
import {readFileSync} from 'node:fs'
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_div'),base='C:/Users/Med/peanlib/survey/rat-normalize/receipts/rat_norm_cross_iff/',norm=JSON.parse(readFileSync(base+'task.json')),nf=JSON.parse(readFileSync(base+'proof.json'))[2],known=new Set(json('pa.json').map(x=>x[0])),custom=nf[0]==='library'?nf[1].filter(x=>!known.has(x[0])):[],body=nf[0]==='library'?nf[2]:nf,full=old.proof,seen=new Set(full[1].map(x=>x[0])),task=['pa',['and',old.task[1],norm[1]],'?'],proof=['library',[...full[1],...custom.filter(x=>!seen.has(x[0]))],['both',full[2],body]]
const R='Peanlib.RatCoreBridge.',S='Peanlib.RatSignedNormalizeBridge.',D='Peanlib.RatDivisionBridge.',P='Peanlib.RatProductBridge.',F='Peanlib.RatSignedFractionSupport.',rows=[]
const div=(a,b)=>'('+S+'divSigned '+a+' '+b+')',mul=(a,b)=>'('+P+'rmul Replay.arithmetic.1 '+a+' '+b+')',qdiv=(a,b)=>'('+D+'rdiv Replay.arithmetic.1 '+a+' '+b+')'
function add(name,b,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratfraction_'+sha(line(task)).slice(0,16),ratIntQuot:true,ratSignedFraction:true,binders:b,args:[],normalizedType:ty,host})}
add('divInt_div_divInt',['a','b','c','d'],'\u2200 (a b c d : Int), '+qdiv(div('a','b'),div('c','d'))+'='+div('(Int.mul a d)','(Int.mul b c)'),F+'divRaw certificate.1 certificate.2 a b c d')
add('divInt_mul_divInt_cancel',['x','hx','n','d'],'\u2200 {x : Int}, x\u22600 \u2192 \u2200 (n d : Int), '+mul(div('n','x'),div('x','d'))+'='+div('n','d'),F+'cancelMul certificate.1 certificate.2 hx n d')
add('divInt_div_divInt_cancel_left',['x','hx','n','d'],'\u2200 {x : Int}, x\u22600 \u2192 \u2200 (n d : Int), '+qdiv(div('n','x'),div('d','x'))+'='+div('n','d'),F+'cancelDivLeft certificate.1 certificate.2 hx n d')
add('divInt_div_divInt_cancel_right',['x','hx','n','d'],'\u2200 {x : Int}, x\u22600 \u2192 \u2200 (n d : Int), '+qdiv(div('x','n'),div('x','d'))+'='+div('d','n'),F+'cancelDivRight certificate.1 certificate.2 hx n d')
save('.work/nnrat-complete/plans-signed-fraction.json',JSON.stringify(rows))
