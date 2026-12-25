import '../tools/proofs.mjs'
import {entries,vars,v,s,mul,eq,lt,le,neg,impl,conj,every,intro,mp,both,lemma,apply,use,request,witness,via,rw,sym,absurd} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,timesLt,notLe,change,weaken} from '../tools/order.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {pos,dvdLE} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [n,m,d,q]=vars('number middle divisor quotient')
const dNonzero=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))
const dPos=pos(d,dNonzero)
lemma('divisor_scalar_bounds',[n,d],[neg(eq(n,0)),dvd(d,n)],conj(lt(0,d),le(d,n)),both(dPos,dvdLE(d,n)))
lemma('divisor_scalar_active',[n,d],[lt(0,d),le(d,n)],neg(eq(n,0)),intro(conflict(0,d,'hyp',change(t=>le(d,t),n,0,'hyp','hyp'))))
const nNonzero=intro(conflict(d,0,change(t=>lt(d,t),n,0,'hyp','hyp'),zero(d)))
const divisorProduct=apply('mul_quotient_of_dvd',[d,n,q])
const qLe=convert(n,d,mul(d,q),mul(d,1),times(d,d,q,1,refl(d),'hyp'),sym(divisorProduct),'ring')
lemma('proper_divisor_quotient_gt_one',[n,d,q],[dvd(d,n),lt(d,n),Q(n,d,q)],lt(1,q),notLe(q,1,intro(conflict(d,n,'hyp',qLe))))
const fromProd=witness(q,'hyp')
const dp=pos(d,intro(mp(eq(n,0),'hyp',via(mul(d,q),sym(),mul(0,q),rw(d,0,'hyp'),'ring'))))
const g=timesLt(1,q,d,d,'hyp',dp,refl(d))
lemma('proper_divisor_product_gt',[n,d,q],[neg(eq(n,0)),eq(mul(d,q),n),lt(1,q)],lt(d,n),
  convert(s(d),n,s(mul(1,d)),mul(q,d),g,'ring',via(mul(d,q),'ring','hyp')))
const mNonzero=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),m,0,'hyp','hyp')])))
const dm=dvdLE(d,m,'hyp',mNonzero)
const mn=strict(m,n,dvdLE(m,n),'hyp')
lemma('divisor_scalar_subset_proper',[n,m,d],[neg(eq(n,0)),dvd(m,n),neg(eq(m,n)),dvd(d,m)],conj(dvd(d,n),lt(d,n)),
  both(apply('dvd_trans',[d,m,n]),leLt(d,m,n,dm,mn)))
lemma('proper_divisor_one_lt',[n,d],[lt(0,d),lt(d,n)],lt(1,n),leLt(1,d,n,'hyp','hyp'))
lemma('divisor_scalar_one_dvd',[n],[],dvd(1,n),use('one_divides',n))
lemma('divisor_scalar_self_dvd',[n],[],dvd(n,n),use('divides_self',n))
lemma('divisor_scalar_lt_irrefl',[n],[lt(n,n)],'bot',mp(lt(n,n),use('lt_irrefl',n),'hyp'))
const ids=['divisor_scalar_bounds','divisor_scalar_active','proper_divisor_quotient_gt_one','proper_divisor_product_gt','divisor_scalar_subset_proper','proper_divisor_one_lt','dvd_trans','divisor_scalar_one_dvd','divisor_scalar_self_dvd','divisor_scalar_lt_irrefl']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_divisor_scalar_membership',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_divisor_scalar_membership',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}

