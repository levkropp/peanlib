import assert from 'node:assert/strict'
import {sourceName} from '../survey/bridges.mjs'
import {codeForTypes} from '../survey/type-dependencies.mjs'
assert.equal(sourceName('Nat.dist_comm'),'``Nat.dist_comm')
assert.equal(sourceName('Nat.succPNat_le_succPNat'),'``Nat.succPNat_le_succPNat')
assert.equal(sourceName('Nat.log2_two'),'``Nat.log2_two')
assert.equal(sourceName("Ordnode.Valid'.rotateL_lemma₁"),"(Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous \"Ordnode\") \"Valid'\") \"rotateL_lemma₁\")")
assert.equal(sourceName('Nat.foo.2.bar'),'('+'Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Nat") "foo") 2) "bar")')
assert.equal(sourceName('Nat.ofDigits_mod_eq_head!'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Nat") "ofDigits_mod_eq_head!")')
assert.equal(sourceName('List.foo?'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "List") "foo?")')
assert.equal(sourceName('Namespace!.item?'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Namespace!") "item?")')
assert.equal(sourceName('Fin.find_mem_find?_decide'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Fin") "find_mem_find?_decide")')
assert.equal(sourceName('Nat.foo!?'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Nat") "foo!?")')
assert.equal(sourceName('Nat.foo!bar'),'(Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "Nat") "foo!bar")')
for(const invalid of ['Nat.foo!;run_cmd','Nat.foo! extra','Nat..foo!','Nat.foo?"','Nat.foo!\naxiom','Nat.foo!.(malicious)','Nat.3x!']){
 assert.throws(()=>sourceName(invalid),/Unsupported Lean source identifier/)
}
const code=codeForTypes(new Map([['Nat.ofDigits_mod_eq_head!',{name:'Nat.ofDigits_mod_eq_head!',path:'Data/Nat/Digits/Lemmas'}]]))
assert.ok(code.includes(sourceName('Nat.ofDigits_mod_eq_head!')))
console.log('Lean source-name quoting preserves existing canonical spellings, safely handles !/? inside names, and rejects injected identifiers.')
