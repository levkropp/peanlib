import fs from 'node:fs';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {auditExactMode,normalizedTypeForDeclaration} from '../../tools/scope-coverage.mjs';
import {loadStorage} from '../../tools/artifact-storage.mjs';
const sha=b=>createHash('sha256').update(b).digest('hex'),read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p));
const p='survey/desktop-semantic-rat-finite-approx-exact/',raw='audit/desktop-entries.json';
const [e]=json(p+raw),c=e.paCertificate,ex=c.exact_import;
assert.equal(e.source,'Rat.finite_rat_abs_sub_lt_one_div_den_sq');
assert.equal(sha(read(p+raw)),'eea24fcb1df1b03813f32c6fb6a0344c85aebe47328ecd33b283ee7e155a2282');
assert.equal(sha(read(e.bridgeFile)),e.bridgeSHA256);
const store=loadStorage(process.cwd());
for(const r of c.supporting_pa_certificates){
 assert.ok(r.proof_path.endsWith('.json.pnc'));r.proof_path=r.proof_path.slice(0,-4);
 assert.deepEqual(json(r.evidence_path).sha256,r.sha256);
 assert.equal(sha(store.bytes(r.proof_path,r.sha256.proof)),r.sha256.proof);
}
for(const d of e.bridgeDependencies)assert.equal(sha(read(d.path).replaceAll('\r\n','\n')),d.sha256,d.path);
const source=read(e.bridgeFile);
e.normalizedType=normalizedTypeForDeclaration(source,e.bridge);ex.normalized_type=e.normalizedType;
ex.fresh_import_path=p+'Release-Gate.lean';ex.fresh_import_sha256=sha(read(ex.fresh_import_path));
ex.fresh_import_report_path=p+'Release-Gate.stock.log';ex.fresh_import_report_sha256=sha(read(ex.fresh_import_report_path));
auditExactMode(e,source,read(ex.fresh_import_path),read(ex.fresh_import_report_path));
assert.deepEqual(e.mathlibTypeAxioms,['propext','Classical.choice','Quot.sound']);
const out=JSON.stringify([e],null,2)+'\n';
if(process.argv.includes('--write'))fs.writeFileSync(p+'entries.json',out);else assert.equal(read(p+'entries.json'),out);
console.log('Desktop Rat finite approximants exact scope record verified: original evidence retained, logical support paths and actual release gate normalized.');
