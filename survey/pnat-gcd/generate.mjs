// Reuse ordinary PA gcd/lcm graph proofs for exact full-domain PNat results.
// New recipes are ordinary proof trees using only already checked lemmas.
import '../../tools/proofs.mjs'
import {vars,eq,mul,lemma,apply,use,both,intro,request,entries,have,sym} from '../../tools/calculus.mjs'
import {gcd as G,lcm as LC,coprime as C} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {iff,reverse} from '../../tools/divisibility.mjs'
import {sameG,flipG,gb,ga} from '../../tools/euclid.mjs'
import {flipC} from '../../tools/coprime.mjs'
import {change} from '../../tools/order.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,c,d,g,h,t]=vars('a b c d g h temp')
const rows=['gcd_unique','lcm_unique','gcd_dvd_left','gcd_dvd_right','dvd_gcd','dvd_lcm_left','dvd_lcm_right','lcm_dvd','gcd_mul_lcm','coprime_iff_gcd_one','coprime_symm','nat_coprime_one_left_iff','nat_coprime_of_dvd_left']
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
L('pnat_gcd_comm',[a,b,g,h],[G(a,b,g),G(b,a,h)],eq(g,h),sameG(a,b,g,h,'hyp',flipG(b,a,h)))
L('pnat_gcd_eq_left',[a,b,g],[G(a,b,g)],iff(eq(g,a),D(a,b)),both(
 intro(change(t=>D(t,b),g,a,'hyp',gb(a,b,g))),intro(sameG(a,b,g,a,'hyp',apply('gcd_of_dvd',[a,b])))))
L('pnat_gcd_one',[a,g],[G(1,a,g)],eq(g,1),sameG(1,a,g,1,'hyp',apply('gcd_of_dvd',[1,a],[use('one_divides',a)])))
L('pnat_gcd_cancel_factor',[a,b,c,g,h],[C(a,c),G(a,b,g),G(a,mul(b,c),h)],eq(g,h),
 sameG(a,mul(b,c),g,h,apply('gcd_mul_coprime_factor',[a,b,c,g]),'hyp'))
const product=mul(a,b)
const cpG=apply('gcd_mul_coprime_factor',[c,a,b,1],[flipC(b,c),apply('gcd_one_of_coprime',[c,a],[flipC(a,c)])])
const cpP=reverse(C(c,product),eq(1,1),apply('coprime_iff_gcd_one',[c,product,1],[cpG]),'rfl')
L('pnat_coprime_mul',[a,b,c],[C(a,c),C(b,c)],C(product,c),flipC(c,product,cpP))
const factorC=apply('nat_coprime_of_dvd_right',[c,b,d])
const factorG=flipG(a,c,a,apply('gcd_of_dvd',[a,c]))
const factorG2=apply('gcd_mul_coprime_factor',[c,a,b,a],[factorC,factorG])
L('pnat_factor_eq_gcd',[a,b,c,d,g],[C(c,d),D(a,c),D(b,d),G(c,mul(a,b),g)],eq(a,g),sameG(c,mul(a,b),a,g,factorG2,'hyp'))
const root=dirname(fileURLToPath(import.meta.url)), out=join(root,'receipts')
mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2), active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){
  const d=request(id),task=[d[0],d[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});
  if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable target changed '+id)
  assert.ok(arithmeticFor(task[1]),id+' is not in the ordinary arithmetic sidecar fragment')
}
const worker=prover([])
try{for(const id of active){
 if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}
 const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8'))
 const result=await worker.verify(task,draft)
 if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}
 assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic)
 const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)
}}finally{await worker.close()}