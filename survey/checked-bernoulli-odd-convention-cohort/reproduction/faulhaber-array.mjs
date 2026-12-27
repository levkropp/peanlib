import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {sum,summation} from '../tools/sums.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
const [a,b,c,d,e,f,g,h,k]=vars('a b c d e f g h k')
const E=(a,b)=>(i,x)=>entry(a,b,i,x)
summation('faulhaber_array',[a,b],E(a,b),i=>readEntry(a,b,i),(i,x,y)=>sameEntry(a,b,i,x,y))
const graph=(a,b)=>({name:'faulhaber_array',params:[a,b],term:E(a,b)})
linearSumLaw('faulhaber_array_scale',[a,b,c,d,k],[graph(a,b),graph(c,d)],x=>x[0],x=>mul(k,x[1]))
linearSumLaw('faulhaber_array_balance',[a,b,c,d,e,f,g,h],[graph(a,b),graph(c,d),graph(e,f),graph(g,h)],x=>add(x[0],x[1]),x=>add(x[2],x[3]))
