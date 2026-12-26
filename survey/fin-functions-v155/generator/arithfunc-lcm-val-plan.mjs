import 'file:///C:/Users/Med/peanlib/survey/nat-rootlane-choose-lcm-upto/val-lcm-helpers.mjs'
import {valuation as V} from 'file:///C:/Users/Med/peanlib/survey/nat-rootlane-choose-lcm-upto/valuation-helpers-next.mjs'
import {vars,eq,le,neg,imp,and,both,intro,mp,apply,lemma,request} from 'file:///C:/Users/Med/peanlib/tools/calculus.mjs'
import {gcd as G,lcm as L} from 'file:///C:/Users/Med/peanlib/tools/graphs.mjs'
import {prime as Pr,divides as dvd} from 'file:///C:/Users/Med/peanlib/tools/sequence.mjs'
import {refl,change,eqLE} from 'file:///C:/Users/Med/peanlib/tools/order.mjs'
import fs from 'node:fs'
const [p,a,b,g,l,e,f,q,r]=vars('amP amA amB amG amL amE amF amQ amR')
const gNZ=intro(mp(eq(a,0),'hyp',apply('dvd_zero_left',[a],[change(t=>dvd(t,a),g,0,'hyp',apply('gcd_dvd_left',[a,b,g]))])))
const lNZ=apply('scope_lcm_nonzero',[a,b,l])
const minLeft=apply('scope_lcm_gcd_val_min_left',[p,a,b,g,e,f,q],['hyp','hyp','hyp',gNZ,'hyp','hyp','hyp','hyp','hyp'])
const minRight=apply('scope_lcm_gcd_val_min_left',[p,b,a,g,f,e,q],['hyp','hyp','hyp',gNZ,apply('gcd_symm',[a,b,g]),'hyp','hyp','hyp','hyp'])
const maxLeft=eqLE(r,f,apply('scope_lcm_val_upper',[p,a,b,l,e,f,r,f],['hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp',refl(f)]),apply('scope_lcm_val_mono',[p,b,l,f,r],['hyp','hyp',lNZ,'hyp','hyp',apply('dvd_lcm_right',[a,b,l])]))
const maxRight=eqLE(r,e,apply('scope_lcm_val_upper',[p,a,b,l,e,f,r,e],['hyp','hyp','hyp','hyp','hyp','hyp','hyp',refl(e),'hyp']),apply('scope_lcm_val_mono',[p,a,l,e,r],['hyp','hyp',lNZ,'hyp','hyp',apply('dvd_lcm_left',[a,b,l])]))
lemma('scope_multiplicative_gcd_lcm_scalar',[p,a,b,g,l,e,f,q,r],[Pr(p),neg(eq(a,0)),neg(eq(b,0)),G(a,b,g),L(a,b,l),V(p,a,e),V(p,b,f),V(p,g,q),V(p,l,r)],and(imp(le(e,f),and(eq(q,e),eq(r,f))),imp(le(f,e),and(eq(q,f),eq(r,e)))),both(intro(both(minLeft,maxLeft)),intro(both(minRight,maxRight))))
const newProof=request('scope_multiplicative_gcd_lcm_scalar')
const old=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/finite-data/prime-set-power-product/scope_prime_set_power_product_finsupp/proof.json','utf8'))
// Deterministically merge original immutable linked library and new checked
// proof with disjoint name prefixes. Built-in lemma references are untouched.
const prefix=(proof,tag)=>{const script=proof[2];const lib=script[0]==='library'?script[1]:[],body=script[0]==='library'?script[2]:script;const names=new Set(lib.map(x=>x[0]));function walk(x){if(!Array.isArray(x))return x;if(x[0]==='use'&&names.has(x[1]))return ['use',tag+x[1],...x.slice(2).map(walk)];return x.map(walk)};return [...lib.map(([id,formula,s])=>[tag+id,formula,walk(s)]),[tag+'formula',proof[1],walk(body)]]}
const proof=['pa',and(old[1],newProof[1]),['library',[...prefix(old,'prev_'),...prefix(newProof,'val_')],['both',['use','prev_formula'],['use','val_formula']]]]
fs.mkdirSync('.work/arithfunc-lcm-val-checked',{recursive:true});fs.writeFileSync('.work/arithfunc-lcm-val-checked/plan.json',JSON.stringify(proof));fs.writeFileSync('.work/arithfunc-lcm-val-checked/new-formula.json',JSON.stringify(newProof[1]));console.log('merged checked draft bytes',JSON.stringify(proof).length,'old formula',JSON.stringify(old[1]).length,'new formula',JSON.stringify(newProof[1]).length)
