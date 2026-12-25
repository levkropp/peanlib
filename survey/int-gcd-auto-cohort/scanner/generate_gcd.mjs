import '../peanlib-public/tools/proofs.mjs'
import {vars,eq,mul,lemma,apply,use,both,intro,request,and} from '../peanlib-public/tools/calculus.mjs'
import {gcd as G,lcm as L,modEq as M} from '../peanlib-public/tools/graphs.mjs'
import {iff} from '../peanlib-public/tools/divisibility.mjs'
import {la,lb} from '../peanlib-public/tools/lcm.mjs'
import {left,right} from '../peanlib-public/tools/calculus.mjs'
import fs from 'node:fs'
import crypto from 'node:crypto'
const [a,b,c,d,l]=vars('a b c d l')
const pair=and(M(a,c,d),M(b,c,d))
lemma('int_mod_eq_lcm_bidir',[a,b,c,d,l],[L(a,b,l)],iff(pair,M(l,c,d)),
 both(intro(apply('mod_eq_lcm',[a,b,c,d,l],[left(M(b,c,d)),right(M(a,c,d))])),
 intro(both(apply('nat_mod_eq_of_dvd',[a,l,c,d],[la(a,b,l)]),apply('nat_mod_eq_of_dvd',[b,l,c,d],[lb(a,b,l)])))))
const pairs={
 nat_gcd_right_comm:['Int.gcd_right_comm'],
 nat_coprime_of_dvd_right:['Int.gcd_eq_one_of_gcd_mul_right_eq_one_left','Int.gcd_eq_one_of_gcd_mul_right_eq_one_right'],
 nat_coprime_dvd_mul_right:['Int.dvd_of_dvd_mul_left_of_gcd_one','Int.dvd_of_dvd_mul_right_of_gcd_one'],
 int_mod_eq_lcm_bidir:['Int.modEq_and_modEq_iff_modEq_lcm'],
}
const rows=[]
for(const [name,sources] of Object.entries(pairs)){
 const proof=request(name),f=proof[1],id='gcdint_auto_'+crypto.createHash('sha256').update(JSON.stringify(f)).digest('hex').slice(0,16)
 fs.writeFileSync('gcd-int-next/auto/tasks/'+id+'.json',JSON.stringify(['pa',f,'?'])+'\n')
 fs.writeFileSync('gcd-int-next/auto/proofs/'+id+'.json',JSON.stringify(proof)+'\n')
 for(const source of sources) rows.push({source,id,alias:'gcdint_auto_'+source.replaceAll('.','_').toLowerCase(),kind:name})
}
fs.writeFileSync('gcd-int-next/auto/proposals.json',JSON.stringify(rows,null,2)+'\n')
console.log(rows.length,'sources',Object.keys(pairs).length,'pins')
