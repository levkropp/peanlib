// Metadata schema, pinned packet identities, and actual local rows.
// A separate official stock import is required before release.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {validatePAOnlyRegistry} from '../tools/pa-only-registry.mjs';
import {identity} from '../tools/pa-core-identity.mjs';
const manifest=JSON.parse(readFileSync(new URL('../sources/pa-only-evidence.json',import.meta.url),'utf8'));
const m=validatePAOnlyRegistry(manifest);assert.equal(m.size,2);
function reject(change){const v=structuredClone(manifest);change(v);assert.throws(()=>validatePAOnlyRegistry(v));}
reject(v=>v.entries.push(v.entries[0]));reject(v=>v.entries[0].directory='survey/../evidence');reject(v=>v.entries[0].alias='Nat.prime_two');reject(v=>v.entries[0].countsTowardExactCoverage=true);reject(v=>v.entries[0].countsTowardSemanticCoverage=true);reject(v=>v.entries[0].sha256.proof='invalid');reject(v=>v.entries[0].targetId='bad');
assert.throws(()=>validatePAOnlyRegistry(manifest,new Set([manifest.entries[0].alias])));
const {read}=await import(pathToFileURL(resolve('tools/environment.mjs')));
for(const [name,p] of m){
 const r=JSON.parse(read(p.evidencePath)),task=JSON.parse(read(p.taskPath)),proof=JSON.parse(read(p.proofPath));assert.deepEqual(r.sha256,p.sha256);assert.equal(r.theory,'pa');assert.equal(identity(task[1],{sugar:true}).key,p.targetId);
 const select=name.endsWith('count_surjectivity_bundle')?'scope_prime_minus_one_mod_3_count_surjective':'scope_prime_minus_one_mod_3_infinite';
 const wanted=name.endsWith('count_surjectivity_bundle')?'pa:c88334655f16be697405d28978c239be18503e55cfd578bc8146e07c12d1b7cc':'pa:d0a600c1235e383dacc63f90486905f71927a160ddae7ce268df5d189043e818';
 const row=proof[2][1].find(x=>x[0]===select);assert.ok(row);assert.equal(identity(row[1],{sugar:true}).key,wanted);assert.notEqual(wanted,p.targetId);
}
console.log('PA-only metadata schema, exact real receipt packet/local targets PASS (no new stock check)');
