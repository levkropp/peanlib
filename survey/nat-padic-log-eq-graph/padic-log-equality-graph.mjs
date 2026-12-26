import './kummer-graph-helpers.mjs'
import {factorization as Fac} from './factorization-helpers.mjs'
import {vars,s,mul,eq,lt,neg,intro,both,via,sym,lemma,apply,use,invoke,request} from '../../tools/calculus.mjs'
import {power as P,log as L} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {bound} from '../../tools/prime.mjs'
import {pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {refl,change} from '../../tools/order.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {stepPower} from '../../tools/power.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [p,n,e,l,x,y,u,v]=vars('prime n exp log pow powNext u v')
const powerDvd=invoke([u,v],[Fac(n,p,u),P(p,u,v)],dvd(v,n),[e,x],[],use('scope_factorization_power_dvd',n,p))
const low=dvdLE(x,n,powerDvd,'hyp')
const high=change(z=>lt(n,z),y,mul(x,p),samePower(p,s(e),y,mul(x,p),'hyp',stepPower(p,e,x)),'hyp')
const forward=apply('log_upper',[p,n,l,s(e),y],[bound(p),pos(n),'hyp',change(z=>lt(z,s(e)),e,l,sym(),refl(s(e))),'hyp'])
const backward=apply('log_unique',[p,n,l,e],['hyp',apply('log_of_bounds',[p,n,e,x],[bound(p),pos(n),'hyp',low,high])])
lemma('scope_padic_log_eq_graph',[p,n,e,l,x,y],[Pr(p),neg(eq(n,0)),Fac(n,p,e),L(p,n,l),P(p,e,x),P(p,s(e),y)],iff(eq(l,e),lt(n,y)),both(intro(forward),intro(backward)))
const id='scope_padic_log_eq_graph',req=request(id),task=[req[0],req[1],'?'];if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,6)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
