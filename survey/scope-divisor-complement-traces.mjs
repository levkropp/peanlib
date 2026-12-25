import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,impl,and,conj,every,all,intro,intros,mp,both,lemma,apply,use,request,witness,via,rw,sym,absurd} from '../tools/calculus.mjs'
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken} from '../tools/order.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {pos,dvdLE} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'

const [n,a,b,c,d]=vars('input left right otherLeft otherRight')
const aNonzero=intro(mp(eq(n,0),'hyp',via(mul(a,b),sym(),mul(0,b),rw(a,0,'hyp'),'ring')))
const bNonzero=intro(mp(eq(n,0),'hyp',via(mul(a,b),sym(),mul(a,0),rw(b,0,'hyp'),'ring')))
const aPos=pos(a,aNonzero),bPos=pos(b,bNonzero)
const aBound=dvdLE(a,n,witness(b,'hyp'),'hyp')
const q=apply('division_quotient',[n,a,b,0],[both(aPos,via(mul(a,b),'ring','hyp'))])
lemma('div_pair_bounds',[n,a,b],[neg(eq(n,0)),eq(mul(a,b),n)],conj(lt(0,a),le(a,n),Q(n,a,b),lt(0,b)),both(aPos,both(aBound,both(q,bPos))))
lemma('div_pair_active',[n,a],[lt(0,a),le(a,n)],neg(eq(n,0)),intro(conflict(0,a,'hyp',change(t=>le(a,t),n,0,'hyp','hyp'))))
const leftProduct=mul(a,b),rightProduct=mul(c,d)
const greater=timesLt(a,c,b,d,'hyp',bPos,'hyp')
const contradict=mp(lt(n,n),use('lt_irrefl',n),change(t=>lt(n,t),rightProduct,n,'hyp',change(t=>lt(t,rightProduct),leftProduct,n,'hyp',greater)))
lemma('div_pair_reverse_order',[n,a,b,c,d],[neg(eq(n,0)),lt(a,c),eq(mul(a,b),n),eq(mul(c,d),n)],lt(d,b),
  notLe(b,d,intro(contradict)))
lemma('div_pair_swap',[n,a,b],[eq(mul(a,b),n)],eq(mul(b,a),n),via(mul(a,b),'ring','hyp'))
lemma('div_pair_one',[],[],conj(Q(1,1,1),eq(mul(1,1),1)),both(apply('division_quotient',[1,1,1,0],[both(refl(1),'ring')]),'ring'))

lemma('div_pair_index_order',[a,b],[le(s(a),b)],lt(a,b),'hyp')
const nzA=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),a,0,'hyp','hyp')])))
lemma('complement_divisor_bounds',[n,a],[neg(eq(n,0)),dvd(a,n)],conj(lt(0,a),le(a,n)),both(pos(a,nzA),dvdLE(a,n)))
lemma('complement_one_dvd',[n],[],dvd(1,n),use('one_divides',n))
lemma('complement_self_dvd',[n],[],dvd(n,n),use('divides_self',n))
const ids=['div_pair_index_order','div_pair_bounds','div_pair_active','div_pair_reverse_order','div_pair_swap','div_pair_one','mul_quotient_of_dvd','complement_divisor_bounds','complement_one_dvd','complement_self_dvd']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_divisor_complement',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_divisor_complement',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}


