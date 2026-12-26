import './carry-helper.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,gen,gens,intro,intros,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,congr,obtain,witness,cases,absurd} from '../../tools/calculus.mjs'
import {power as P,centralBinom as Z} from '../../tools/graphs.mjs'
import {inc} from '../../tools/log-division.mjs'
import {readChoose} from '../../tools/pascal.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {stepPower,powerValue,setPower} from '../../tools/power.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {refl,zero,fromEq,trans,times,timesLt,convert,change,ltLe,weaken,plusLt,posSucc,conflict,eqLE} from '../../tools/order.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,k,x,y,a,b,c,d,u,v,w,t]=vars('index offset power choose priorPower priorChoose c d u v w t')
const values=[1,2,6,20,mul(14,5)]
lemma('scope_central_value_0',[x],[Z(0,x)],eq(x,1),apply('nat_central_binom_zero',[x]))
for(let j=1;j<=4;j++){
 const known=values[j],prev=values[j-1],rel=apply('nat_succ_mul_central_binom_succ',[j-1,x,y],[change(t=>Z(t,x),j,inc(j-1),'ring','hyp'),'hyp'])
 const valEq=apply('scope_central_value_'+(j-1),[y])
 const calc4=via(mul(14,20),congr(t,mul(t,20),mul(2,inc(mul(2,3))),14,'ring'),mul(14,mul(5,4)),congr(t,mul(14,t),20,mul(5,4),'ring'),sym(use('mul_assoc',14,5,4)))
 const products=via(mul(inc(j-1),x),'ring',mul(mul(2,inc(mul(2,j-1))),y),rel,rw(y,prev,valEq,j===4?calc4:'ring'))
 lemma('scope_central_value_'+j,[x],[Z(j,x)],eq(x,known),readChoose(mul(2,j-1),j-1,y,mulCancel(x,known,j,products,nonzero(j,posSucc(j-1)))))
}
const pow2=setPower(4,s(1),2,16,'ring',powerValue(4,s(1),mul(4,4),16,'ring',stepPower(4,1,4,use('power_at_one',4))))
const pow3=setPower(4,s(2),3,mul(16,4),'ring',stepPower(4,2,16,pow2))
const targetVal=mul(14,5),prevPow=mul(16,4),fullPow=mul(prevPow,4)
const pow4=setPower(4,s(3),4,fullPow,'ring',stepPower(4,3,prevPow,pow3))
const leftSmall=via(mul(add(2,14),4),congr(t,mul(t,4),16,add(2,14),'ring'),add(mul(2,4),mul(14,4)),use('add_mul',2,14,4),congr(t,add(t,mul(14,4)),mul(2,4),8,'ring'))
const rightSmall=via(add(mul(14,1),mul(14,4)),congr(t,add(t,mul(14,4)),14,mul(14,1),'ring'),mul(14,add(1,4)),sym(use('mul_add',14,1,4)),congr(t,mul(14,t),add(1,4),5,'ring'))
const valueStrict=convert(s(prevPow),targetVal,s(add(8,mul(14,4))),add(14,mul(14,4)),plusLt(8,14,mul(14,4),mul(14,4),witness(5,'ring'),refl(mul(14,4))),congr(t,s(t),prevPow,add(8,mul(14,4)),leftSmall),rightSmall)
const strictSmall=convert(s(fullPow),mul(4,targetVal),s(fullPow),mul(targetVal,4),timesLt(prevPow,targetVal,4,4,valueStrict,posSucc(3),refl(4)),'rfl',use('mul_comm',targetVal,4))
const baseStrict=rw(x,fullPow,samePower(4,4,x,fullPow,'hyp',pow4),rw(y,targetVal,apply('scope_central_value_4',[y]),strictSmall))
lemma('scope_central_lower_base_four',[x,y],[P(4,4,x),Z(4,y)],lt(x,mul(4,y)),baseStrict)
const pow1=use('power_at_one',4)
const baseWeak=rw(x,4,samePower(4,1,x,4,'hyp',pow1),rw(y,2,apply('scope_central_value_1',[y]),witness(0,'ring')))
lemma('scope_central_weak_base_one',[x,y],[P(4,1,x),Z(1,y)],le(x,mul(mul(2,1),y)),baseWeak)
const nextPow=samePower(4,s(n),x,mul(a,4),'hyp',stepPower(4,n,a))
const nextCB=apply('nat_succ_mul_central_binom_succ',[n,y,b],[change(t=>Z(t,y),s(n),inc(n),'ring','hyp'),'hyp'])
const strictTarget=mul(s(n),y),strictMid=mul(mul(n,b),4)
const strictPart=convert(s(x),strictMid,s(mul(a,4)),mul(mul(n,b),4),timesLt(a,mul(n,b),4,4,'hyp',posSucc(3),refl(4)),congr(t,s(t),x,mul(a,4),nextPow))
const strictWeak=convert(strictMid,strictTarget,mul(mul(n,b),4),mul(mul(2,inc(mul(2,n))),b),witness(mul(2,b),'ring'),'ring',via(mul(inc(n),y),sym(nextCB),'ring'))
lemma('scope_central_lower_forward_step',[n,a,b,x,y],[P(4,n,a),Z(n,b),P(4,s(n),x),Z(s(n),y),lt(a,mul(n,b))],lt(x,strictTarget),ltLe(x,strictMid,strictTarget,strictPart,strictWeak))
const weakMid=mul(mul(mul(2,n),b),4),weakTarget=mul(mul(2,s(n)),y)
const weakPart=convert(x,weakMid,mul(a,4),weakMid,times(a,mul(mul(2,n),b),4,4,'hyp',refl(4)),nextPow)
const targetEq=via(mul(2,mul(inc(n),y)),'ring',congr(t,mul(2,t),mul(inc(n),y),mul(mul(2,inc(mul(2,n))),b),nextCB))
const weakWeak=convert(weakMid,weakTarget,weakMid,mul(2,mul(mul(2,inc(mul(2,n))),b)),witness(mul(4,b),'ring'),'ring',sym(targetEq))
lemma('scope_central_weak_forward_step',[n,a,b,x,y],[P(4,n,a),Z(n,b),P(4,s(n),x),Z(s(n),y),le(a,mul(mul(2,n),b))],le(x,weakTarget),trans(x,weakMid,weakTarget,weakPart,weakWeak))
const at=(n,weak)=>{const [x,y]=vars('valuePow valueCentral');return every([x,y],impl(P(4,n,x),Z(n,y),weak?le(x,mul(mul(2,n),y)):lt(x,mul(n,y))))}
function offsetProof(start,weak){
 const offset=k=>add(start,k),goal=k=>at(offset(k),weak)
 const p0=weak?'scope_central_weak_base_one':'scope_central_lower_base_four',p1=weak?'scope_central_weak_forward_step':'scope_central_lower_forward_step'
 const base=gens([x,y],intros(2,change(t=>weak?le(x,mul(mul(2,t),y)):lt(x,mul(t,y)),start,offset(0),'ring',apply(p0,[x,y],[change(t=>P(4,t,x),offset(0),start,'ring','hyp'),change(t=>Z(t,y),offset(0),start,'ring','hyp')]))))
 const ih=invoke([u,v],[P(4,offset(k),u),Z(offset(k),v)],weak?le(u,mul(mul(2,offset(k)),v)):lt(u,mul(offset(k),v)),[a,b])
 const stepResult=apply(p1,[offset(k),a,b,x,y],['hyp','hyp',change(t=>P(4,t,x),offset(s(k)),s(offset(k)),'ring','hyp'),change(t=>Z(t,y),offset(s(k)),s(offset(k)),'ring','hyp'),ih])
 const step=gens([x,y],intros(2,readPower(4,offset(k),a,readChoose(mul(2,offset(k)),offset(k),b,change(t=>weak?le(x,mul(mul(2,t),y)):lt(x,mul(t,y)),s(offset(k)),offset(s(k)),'ring',stepResult)))))
 return induct(k,base,step)
}
lemma('scope_central_lower_offset',[],[],all(k,at(add(4,k),false)),offsetProof(4,false))
lemma('scope_central_weak_offset',[],[],all(k,at(add(1,k),true)),offsetProof(1,true))
lemma('scope_four_pow_lt_mul_central_binom',[n,x,y],[le(4,n),P(4,n,x),Z(n,y)],lt(x,mul(n,y)),obtain(k,eq(add(4,k),n),'hyp',change(t=>lt(x,mul(t,y)),add(4,k),n,'hyp',invoke([u,v],[P(4,add(4,k),u),Z(add(4,k),v)],lt(u,mul(add(4,k),v)),[x,y],[change(t=>P(4,t,x),n,add(4,k),sym(),'hyp'),change(t=>Z(t,y),n,add(4,k),sym(),'hyp')],spec(t,at(add(4,t),false),k,use('scope_central_lower_offset'))))))
lemma('scope_four_pow_le_two_mul_self_mul_central_binom',[n,x,y],[lt(0,n),P(4,n,x),Z(n,y)],le(x,mul(mul(2,n),y)),obtain(k,eq(add(1,k),n),'hyp',change(t=>le(x,mul(mul(2,t),y)),add(1,k),n,'hyp',invoke([u,v],[P(4,add(1,k),u),Z(add(1,k),v)],le(u,mul(mul(2,add(1,k)),v)),[x,y],[change(t=>P(4,t,x),n,add(1,k),sym(),'hyp'),change(t=>Z(t,y),n,add(1,k),sym(),'hyp')],spec(t,at(add(1,t),true),k,use('scope_central_weak_offset'))))))
import {entries} from '../../tools/calculus.mjs'
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_central_binomial_lower_bundle',[],[],and(formula('scope_four_pow_lt_mul_central_binom'),formula('scope_four_pow_le_two_mul_self_mul_central_binom')),both(use('scope_four_pow_lt_mul_central_binom'),use('scope_four_pow_le_two_mul_self_mul_central_binom')))
const id=process.argv[2]??'scope_central_binomial_lower_bundle',req=request(id),task=[req[0],req[1],'?'];if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
