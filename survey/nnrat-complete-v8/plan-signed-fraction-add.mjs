import {json,save,sha,line} from '../../tools/environment.mjs'
import {readFileSync} from 'node:fs'
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_add'),base='C:/Users/Med/peanlib/survey/rat-normalize/receipts/rat_norm_cross_iff/',norm=JSON.parse(readFileSync(base+'task.json')),nf=JSON.parse(readFileSync(base+'proof.json'))[2],known=new Set(json('pa.json').map(x=>x[0])),custom=nf[0]==='library'?nf[1].filter(x=>!known.has(x[0])):[],body=nf[0]==='library'?nf[2]:nf,full=old.proof,seen=new Set(full[1].map(x=>x[0]))
const v=i=>['v',i],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b]
const ap=v(5),an=v(4),bp=v(3),bn=v(2),cp=v(1),cn=v(0),L=add(add(mul(add(ap,bp),cp),mul(add(an,bn),cn)),add(add(mul(an,cp),mul(ap,cn)),add(mul(bn,cp),mul(bp,cn)))),Rr=add(add(mul(add(an,bn),cp),mul(add(ap,bp),cn)),add(add(mul(ap,cp),mul(an,cn)),add(mul(bp,cp),mul(bn,cn))));let f=eq(L,Rr),p='ring';for(let i=0;i<6;i++){f=['all',f];p=['gen',p]}
const task=['pa',['and',old.task[1],['and',norm[1],f]],'?'],proof=['library',[...full[1],...custom.filter(x=>!seen.has(x[0]))],['both',full[2],['both',body,p]]],S='Peanlib.RatSignedNormalizeBridge.',A='Peanlib.RatAdditionBridge.',F='Peanlib.RatSignedFractionAddSupport.',rows=[]
const div=(a,b)=>'('+S+'divSigned '+a+' '+b+')',sum=(a,b)=>'('+A+'radd Replay.arithmetic.1 '+a+' '+b+')'
function addrow(name,b,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratfractionadd_'+sha(line(task)).slice(0,16),ratInvSupport:true,ratDivisionSupport:true,ratIntQuot:true,ratSignedFraction:true,ratFractionAdd:true,binders:b,args:[],normalizedType:ty,host})}
addrow('add_divInt',['a','b','d'],'\u2200 (a b d : Int), '+div('(Int.add a b)','d')+'='+sum(div('a','d'),div('b','d')),'('+F+'addRawSame certificate.1 certificate.2.1 certificate.2.2 a b d).symm')
addrow('mkRat_add_mkRat_of_den',['a','b','d','h'],'\u2200 (a b : Int) {d : Nat}, d\u22600 \u2192 '+sum('('+S+'normSigned a d)','('+S+'normSigned b d)')+'='+S+'normSigned (Int.add a b) d',F+'addRawSame certificate.1 certificate.2.1 certificate.2.2 a b (Int.ofNat d)')
save('.work/nnrat-complete/plans-signed-fraction-add.json',JSON.stringify(rows))
