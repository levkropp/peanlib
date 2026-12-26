import '../../../tools/proofs.mjs'
import './divisor-power-complete-helper.mjs'
import {entries,and,pack,lemma,request,use} from '../../../tools/calculus.mjs'
import fs from 'node:fs'
const ids=['beta_append','nat_prime_one_lt','scope_prime_power_divisor_iff','power_mono_exponent','power_strict_exponent','power_pos']
lemma('scope_prime_power_divisor_range_fold_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const req=request('scope_prime_power_divisor_range_fold_bundle')
fs.mkdirSync('.work/divisor-power-fold-build',{recursive:true});fs.writeFileSync('.work/divisor-power-fold-build/plan.json',JSON.stringify(req))
console.log('proof bytes',JSON.stringify(req).length)


