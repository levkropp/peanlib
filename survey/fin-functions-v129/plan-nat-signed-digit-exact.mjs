import '../../tools/proofs.mjs';
import {vars,add,mul,eq,lemma,request} from '../../tools/calculus.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [a,b,p,n]=vars('digit_signed_a digit_signed_b digit_signed_p digit_signed_n'),nat=x=>[x,0],neg=([p,n])=>[n,p],sum=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],prod=(x,y)=>[add(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[1],y[0]),mul(x[0],y[1]))];
const X=[p,n],Z=[0,1],L=sum(nat(a),prod(Z,sum(nat(b),prod(Z,X)))),R=sum(sum(nat(a),neg(nat(b))),X);lemma('digit_signed_alt_two',[a,b,p,n],[],eq(add(L[0],R[1]),add(L[1],R[0])),'ring');
const r=request('digit_signed_alt_two'),known=new Set(json('pa.json').map(e=>e[0])),lib=r[2][0]==='library'?r[2][1].filter(e=>!known.has(e[0])):[],pf=r[2][0]==='library'?r[2][2]:r[2],ast=r[1],proof=['library',lib,pf],task=['pa',ast,'?'],id='digitsignedalt_'+sha(line(task)).slice(0,16),P='Peanlib.NatSignedDigitExact.';
const rows=[{name:'Nat.ofDigits_neg_one',task,ast,proof,id,binders:['l'],host:P+'alternateIdentity certificate l',normalizedType:`∀ l:List Nat, ${P}horn (-1:Int) l=${P}alternate l`,normalizedOnly:true,rawFirst:false,polymorphic:false,natSignedDigitSupport:true}];
const compact=saveCompactPlan('.work/fin-functions/plans-nat-signed-digit-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);