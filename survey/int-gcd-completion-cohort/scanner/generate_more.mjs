import '../peanlib-public/tools/proofs.mjs'
import {vars,eq,lemma,apply,use,request,all,imp,invoke} from '../peanlib-public/tools/calculus.mjs'
import {gcd as G} from '../peanlib-public/tools/graphs.mjs'
import {divides as D} from '../peanlib-public/tools/sequence.mjs'
import {iff,forward,reverse} from '../peanlib-public/tools/divisibility.mjs'
import {ga,gb,intoG,sameDivisors,sameG} from '../peanlib-public/tools/euclid.mjs'
import fs from 'node:fs'
import crypto from 'node:crypto'
const [a,r,m,g,h,d]=vars('a r m g h d')
const common=all(d,imp(D(d,m),iff(D(d,r),D(d,a))))
const relate=(x,p)=>invoke([d],[D(d,m)],iff(D(d,r),D(d,a)),[x],[p])
lemma('signed_gcd_equivalent_divisors',[a,r,m,g,h],[G(r,m,g),G(a,m,h),common],eq(g,h),
 sameDivisors(g,h,
   intoG(a,m,h,g,forward(D(g,r),D(g,a),relate(g,gb(r,m,g)),ga(r,m,g)),gb(r,m,g)),
   intoG(r,m,g,h,reverse(D(h,r),D(h,a),relate(h,gb(a,m,h)),ga(a,m,h)),gb(a,m,h))))
lemma('gcd_zero_zero_unique',[g],[G(0,0,g)],eq(g,0),sameG(0,0,g,0,'hyp',use('gcd_zero_left',0)))
const pairs={
 signed_gcd_equivalent_divisors:['Int.gcd_emod'],
 gcd_zero_zero_unique:['Int.ne_zero_of_gcd']
}
const rows=[]
for(const [name,sources] of Object.entries(pairs)){
 const proof=request(name),f=proof[1],id='gcdmore_auto_'+crypto.createHash('sha256').update(JSON.stringify(f)).digest('hex').slice(0,16)
 fs.writeFileSync('gcd-int-completion/auto/tasks/'+id+'.json',JSON.stringify(['pa',f,'?'])+'\n')
 fs.writeFileSync('gcd-int-completion/auto/proofs/'+id+'.json',JSON.stringify(proof)+'\n')
 for(const source of sources) rows.push({source,id,alias:'gcdmore_auto_'+source.replaceAll('.','_').toLowerCase(),kind:name})
}
fs.writeFileSync('gcd-int-completion/auto/proposals.json',JSON.stringify(rows,null,2)+'\n')
console.log(rows.length,'sources',Object.keys(pairs).length,'pins')
