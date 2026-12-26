import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,intro,mp,both,left,right,lemma,apply,use,request,witness,via,rw,sym,cases} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,trans,notLt,change,convert,plus} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [a,b,p,t]=vars('leftCode rightCode pairing tag')
const Pair=(a,b,p)=>and(imp(lt(a,b),eq(p,add(mul(b,b),a))),imp(le(b,a),eq(p,add(add(mul(a,a),a),b))))
const pSmall=(a,b,p)=>mp(lt(a,b),left(imp(le(b,a),eq(p,add(add(mul(a,a),a),b)))))
const pLarge=(a,b,p)=>mp(le(b,a),right(imp(lt(a,b),eq(p,add(mul(b,b),a)))),notLt(a,b))
const sq=b=>mul(b,b)
const small=b=>add(sq(b),a),large=a=>add(add(sq(a),a),b)
const lowA=change(q=>le(a,q),small(b),p,sym(pSmall(a,b,p)),witness(sq(b)))
const lowB=change(q=>le(b,q),small(b),p,sym(pSmall(a,b,p)),trans(b,sq(b),small(b),use('self_le_square',b),witness(a)))
const highA=change(q=>le(a,q),large(a),p,sym(pLarge(a,b,p)),witness(add(sq(a),b)))
const highB=change(q=>le(b,q),large(a),p,sym(pLarge(a,b,p)),witness(add(sq(a),a)))
lemma('scope_code_pair_bounds',[a,b,p],[Pair(a,b,p)],and(le(a,p),le(b,p)),cases(and(le(a,p),le(b,p)),lt(a,b),both(lowA,lowB),both(highA,highB)))
const pTag=add(mul(2,mul(2,p)),4)
const cTag=add(mul(2,add(mul(2,p),1)),4)
const rTag=add(add(mul(2,mul(2,p)),1),4)
const fTag=add(add(mul(2,add(mul(2,p),1)),1),4)
const smallPair=apply('scope_code_pair_bounds',[a,b,p])
function bound(id,code,extra){
const big=witness(add(mul(3,p),extra))
lemma(id,[a,b,p],[Pair(a,b,p)],and(lt(a,code),lt(b,code)),both(leLt(a,p,code,left(le(b,p),smallPair),big),leLt(b,p,code,right(le(a,p),smallPair),big)))
}
bound('scope_code_pair_tag',pTag,3)
bound('scope_code_comp_tag',cTag,5)
bound('scope_code_prec_tag',rTag,4)
lemma('scope_code_rfind_tag',[p],[],lt(p,fTag),witness(add(mul(3,p),6)))
const ids=['scope_code_pair_tag','scope_code_comp_tag','scope_code_prec_tag','scope_code_rfind_tag']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_code_bounds';lemma(bundle,[],[],conj(...ids.map(form)),both(use(ids[0]),both(use(ids[1]),both(use(ids[2]),use(ids[3])))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='partrec_bounds_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
