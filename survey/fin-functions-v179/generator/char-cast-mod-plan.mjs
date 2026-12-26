import fs from 'node:fs';import 'file:///C:/Users/Med/peanlib/tools/proofs.mjs';
import {entries,conj,pack,lemma,use,request} from 'file:///C:/Users/Med/peanlib/tools/calculus.mjs';
const ids=['mod_eq_gap','nat_mod_eq_eq_of_lt_of_lt','nat_mod_eq_modulus_mul_add','dvd_antisymm','nat_mod_eq_zero_iff_dvd'];
lemma('scope_characteristic_cast_modulus_bundle',[],[],conj(...ids.map(n=>entries.get(n).formula)),pack(...ids.map(n=>use(n))));
const proof=request('scope_characteristic_cast_modulus_bundle');fs.mkdirSync('.work/char-cast-mod-plan',{recursive:true});fs.writeFileSync('.work/char-cast-mod-plan/plan.json',JSON.stringify(proof));console.log('full PA characteristic cast arithmetic laws',JSON.stringify(proof).length);
