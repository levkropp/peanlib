// Source-only draft for direct object-language PA arithmetic used by
// arbitrary signed finite-orbit witness transport. Do not invoke checker here.
import fs from 'node:fs'
import {vars,add,eq,le,imp,ex,every,gens,intro,conj,pack,lemma,use,mp,request} from '../peanlib-release-cloud/tools/calculus.mjs'
const [a,b,c,k]=vars('a b c k')
const comm=every([a,b],eq(add(a,b),add(b,a)))
const assoc=every([a,b,c],eq(add(add(a,b),c),add(a,add(b,c))))
const cancel=every([a,b,k],imp(eq(add(k,a),add(k,b)),eq(a,b)))
// The exact gap is algebraically unique; the ordered existence is the PA
// le graph itself (an existential additive witness).
const gap=every([a,b],imp(le(a,b),ex(k,eq(add(a,k),b))))
lemma('scope_samecycle_exponent_arithmetic',[],[],conj(comm,assoc,cancel,gap),
  pack(gens([a,b],use('add_comm',a,b)),
       gens([a,b,c],'ring'),
       gens([a,b,k],intro(mp(eq(add(k,a),add(k,b)),use('add_left_cancel',a,b,k),'hyp'))),
       gens([a,b],intro('hyp'))))
fs.writeFileSync('exponent-pa-request.json',JSON.stringify(request('scope_samecycle_exponent_arithmetic'),null,2)+'\n')
