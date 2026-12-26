// Valuation equality algebra and exact leaf comparison under period slack.
import '../../tools/proofs.mjs';
import './primitive-quotient-stage.mjs';
import './primitive-order-stage.mjs';
import {Slack}from'./primitive-good-stage.mjs';
import {Per,least,multPeriod}from'../../.work/prime-cyclic-period-helpers.mjs';
import {valuation as Val,openVal,joint}from'../nat-valuation-more/valuation-helpers-next.mjs';
import {vars,s,add,mul,eq,lt,le,neg,imp,and,conj,every,impl,all,ex,exists,gen,gens,intro,intros,obtain,unpack,both,left,right,have,invoke,lemma,request,apply,use,mp,cases,sym,via,rw}from'../../tools/calculus.mjs';
import {power as P}from'../../tools/graphs.mjs';
import {divides as D,prime as Pr}from'../../tools/sequence.mjs';
import {nonzero}from'../../tools/prime.mjs';
import {eqLE,change,refl}from'../../tools/order.mjs';
import {forward,reverse,iff}from'../../tools/divisibility.mjs';
import {pathToFileURL}from'node:url';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[p,a,b,c,d,e,f,r,v,u,w,q,o,t,U,V,x,y,z,k,A,B,C,D0]=vars('valP valA valB valC valD valE valF valR valPower valU valW valQ valOrder valT valBig valSmall valX valY valZ valK valEA valEB valEC valED');
const ValEq=(p,a,b)=>{const[e,f]=vars('valEqL valEqR');return every([e,f],impl(Val(p,a,e),Val(p,b,f),eq(e,f)))};
const eqVal=(p,a,b,e,f,h='hyp',l='hyp',r='hyp')=>{const[e0,f0]=vars('valEqFreshL valEqFreshR');return invoke([e0,f0],[Val(p,a,e0),Val(p,b,f0)],eq(e0,f0),[e,f],[l,r],h)};
const PowerDiv=(p,n,r)=>{const v=vars('powerDivFresh')[0];return all(v,imp(P(p,r,v),D(v,n)))};
const PowerEq=(p,a,b)=>{const[r,v]=vars('powerEqExp powerEqVal');return every([r,v],imp(P(p,r,v),iff(D(v,a),D(v,b))))};
const low=(p,n,k)=>{const e=vars('valLow')[0];return all(e,imp(Val(p,n,e),le(k,e)))};
const atPow=(p,n,e,v,h='hyp',pow='hyp')=>{const w=vars('atPowFresh')[0];return invoke([w],[P(p,e,w)],D(w,n),[v],[pow],h)};
const readVal=(p,n,e,body)=>obtain(e,Val(p,n,e),use('scope_valuation_val_total',p,n),body);
const valMul=(p,a,b,z,e,f,h='hyp',ha='hyp',hb='hyp')=>{const[z0,e0,f0]=vars('mulValZ mulValE mulValF');return invoke([z0,e0,f0],[Val(p,mul(a,b),z0),Val(p,a,e0),Val(p,b,f0)],eq(z0,add(e0,f0)),[z,e,f],[],apply('scope_valuation_val_mul_prime',[p,a,b],[h,ha,hb]))};
lemma('primitive_val_eq_refl',[p,a],[],ValEq(p,a,a),gens([e,f],intros(2,apply('scope_valuation_val_unique',[p,a,e,f]))));
lemma('primitive_val_eq_symm',[p,a,b],[ValEq(p,a,b)],ValEq(p,b,a),gens([e,f],intros(2,sym(eqVal(p,a,b,f,e)))));
lemma('primitive_val_eq_trans',[p,a,b,c],[ValEq(p,a,b),ValEq(p,b,c)],ValEq(p,a,c),gens([e,f],intros(2,readVal(p,b,r,via(r,eqVal(p,a,b,e,r),eqVal(p,b,c,r,f))))));
const noVal=(p,n,e,h='hyp')=>{const v=vars('zeroValFresh')[0];return invoke([v],[Val(p,n,v)],eq(v,0),[e],[],apply('scope_valuation_val_of_not_dvd',[p,n],[h]))};
lemma('primitive_val_eq_nodiv',[p,a,b],[neg(D(p,a)),neg(D(p,b))],ValEq(p,a,b),gens([e,f],intros(2,via(0,noVal(p,a,e),sym(noVal(p,b,f))))));
const productEq=via(add(A,B),valMul(p,a,b,e,A,B,'hyp',nonzero(a),nonzero(b)),add(C,D0),rw(A,C,eqVal(p,a,c,A,C),rw(B,D0,eqVal(p,b,d,B,D0))),sym(valMul(p,c,d,f,C,D0,'hyp',nonzero(c),nonzero(d))));
lemma('primitive_val_eq_mul',[p,a,b,c,d],[Pr(p),lt(0,a),lt(0,b),lt(0,c),lt(0,d),ValEq(p,a,c),ValEq(p,b,d)],ValEq(p,mul(a,b),mul(c,d)),gens([e,f],intros(2,readVal(p,a,A,readVal(p,b,B,readVal(p,c,C,readVal(p,d,D0,productEq)))))));
const powDivAt=(p,n,e)=>{const q=vars('powDivUnit')[0];return openVal(p,n,e,q,apply('scope_valuation_joint_power_dvd',[p,n,e,q]))};
function exponentLe(p,a,b,e,f,rev=false){const[v0,r0,w0]=vars('valTransferPower valTransferExp valTransferActual');const eqLaw=invoke([r0,v0],[P(p,r0,v0)],iff(D(v0,rev?b:a),D(v0,rev?a:b)),[e,w0]);const transfer=gen(w0,intro((rev?reverse:forward)(D(w0,rev?b:a),D(w0,rev?a:b),eqLaw,atPow(p,a,e,w0,powDivAt(p,a,e)))));const lowProof=forward(PowerDiv(p,b,e),low(p,b,e),apply('scope_valuation_pow_dvd_iff_prime',[p,b,e],['hyp',nonzero(b)]),transfer);const f0=vars('valLowF')[0];return invoke([f0],[Val(p,b,f0)],le(e,f0),[f],[],lowProof)}
lemma('primitive_val_eq_of_power_div_equiv',[p,a,b],[Pr(p),lt(0,a),lt(0,b),PowerEq(p,a,b)],ValEq(p,a,b),gens([e,f],intros(2,eqLE(e,f,exponentLe(p,a,b,e,f),exponentLe(p,b,a,f,e,true)))));
// U+1=a^d, V+1=a^t where d=q*t. If p divides V, the geometric
// quotient lemma makes every prime-power divisibility test on U and V agree.
const pd=change(j=>P(a,j,add(U,1)),d,mul(t,q),via(mul(q,t),'hyp','ring'),'hyp');
const powEquiv=gens([r,v],intro(apply('primitive_exponent_preserves_prime_power',[p,a,t,q,V,U,r,v],['hyp','hyp','hyp','hyp',pd,'hyp'])));
const divisible=apply('primitive_val_eq_of_power_div_equiv',[p,U,V],['hyp','hyp','hyp',powEquiv]);
const perD=forward(D(p,U),Per(p,a,d),apply('primitive_period_dvd_difference',[p,a,d,U]));
const orderD=apply('lucas_min_period_divides',[p,a,o,d],['hyp','hyp','hyp',perD]);
const orderT=reverse(D(o,d),D(o,t),apply('primitive_slack_remove_factor',[q,o,d,t]),orderD); // Correct forward orientation below.
const perT=obtain(k,eq(mul(o,k),t),forward(D(o,d),D(o,t),apply('primitive_slack_remove_factor',[q,o,d,t]),orderD),change(j=>Per(p,a,j),mul(o,k),t,'hyp',multPeriod(p,a,o,k)));
const noU=intro(mp(D(p,V),'hyp',reverse(D(p,V),Per(p,a,t),apply('primitive_period_dvd_difference',[p,a,t,V]),perT)));
const nodiv=apply('primitive_val_eq_nodiv',[p,U,V],[noU,'hyp']);
lemma('primitive_dp_leaf_valuation_eq',[p,a,o,q,d,t,U,V],[Pr(p),lt(0,o),Per(p,a,o),least(p,a,o),lt(0,q),neg(D(p,q)),eq(d,mul(q,t)),Slack(q,o,d),P(a,d,add(U,1)),P(a,t,add(V,1)),lt(0,U),lt(0,V)],ValEq(p,U,V),cases(ValEq(p,U,V),D(p,V),divisible,nodiv));
export {Val,ValEq,eqVal,readVal,valMul,PowerDiv,PowerEq};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of ['primitive_val_eq_mul','primitive_val_eq_of_power_div_equiv','primitive_dp_leaf_valuation_eq'].slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),r=await worker.verify(task,req,{retainArtifacts:true});if(!r.ok){console.log(r.trial.issues?.map(x=>({reason:x.reason,path:x.path})));throw Error('PA valuation leaf rejected')}const dir=here('.work/primitive-progression-stage',id);saveResult(r,dir);installReplayArtifacts(r,dir);console.log('VERIFIED PA PREREQUISITE',id)}}finally{await worker.close()}}

