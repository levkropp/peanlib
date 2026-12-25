import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,timesLt,notLe,change,weaken,plus,succLe,trans,unsucc} from '../tools/order.mjs'
import {entry as E,divides as dvd} from '../tools/sequence.mjs'
import {quotient as Q,power as P} from '../tools/graphs.mjs'
import {pos,dvdLE} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [n,m,d,q]=vars('number middle divisor quotient')
const dNonzero=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))
lemma('sigma_divisor_bounds',[n,d],[neg(eq(n,0)),dvd(d,n)],conj(lt(0,d),le(d,n)),both(pos(d,dNonzero),dvdLE(d,n)))
lemma('sigma_divisor_active',[n,d],[lt(0,d),le(d,n)],neg(eq(n,0)),intro(conflict(0,d,'hyp',change(t=>le(d,t),n,0,'hyp','hyp'))))
lemma('sigma_divisor_one',[n],[],dvd(1,n),use('one_divides',n))
lemma('sigma_divisor_self',[n],[],dvd(n,n),use('divides_self',n))
lemma('sigma_reflexive',[n],[],eq(n,n),'rfl')

const ids=['nat_gcd_mul_gcd_eq_iff_dvd_mul_of_coprime','nat_gcd_mul_of_coprime_of_dvd','nat_coprime_of_dvd_right','nat_coprime_of_dvd_left','coprime_symm','gcd_dvd_right','power_mul_bases','power_one_base','power_at_one','dvd_trans','beta_append','sigma_divisor_bounds','sigma_divisor_active','sigma_divisor_one','power_at_zero']
const F=id=>{const r=entries.get(id);if(!r)throw Error(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_sigma_coprime_product';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
