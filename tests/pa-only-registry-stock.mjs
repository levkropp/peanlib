// Opt-in release fixture: actual import and an independently checked new proof
// that consumes one constituent from the full PA packet (not a source match).
import assert from 'node:assert/strict';
import {mkdirSync,mkdtempSync,existsSync,readFileSync,writeFileSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {identity} from '../tools/pa-core-identity.mjs';
const alias='pa_only_prime_minus_one_progression_bundle';
const full='pa:b0c6e8c5359e3fde6047bf7bc78462703e57f014eab5b9de9b0c16002e1d2cc4';
const inf='pa:d0a600c1235e383dacc63f90486905f71927a160ddae7ce268df5d189043e818';
const local='scope_prime_minus_one_mod_3_infinite';
mkdirSync('.work',{recursive:true});const d=mkdtempSync(resolve('.work','pa-only-registry-stock-'));
const cli=(a,wantOK=true)=>{const r=spawnSync(process.execPath,['peanlib.mjs',...a],{encoding:'utf8',maxBuffer:64*1024*1024});if(wantOK){assert.equal(r.status,0,r.stderr+'\n'+r.stdout.slice(-1000));return JSON.parse(r.stdout);}assert.notEqual(r.status,0,'Unexpected acceptance');return r.stderr+r.stdout};
const found=cli(['pa-search',alias,'--limit','1']);assert.equal(found.results[0].name,alias);assert.equal(found.results[0].aliases[0].targetId,full);assert.equal(found.results[0].aliases[0].countsTowardExactCoverage,false);assert.equal(found.results[0].aliases[0].countsTowardSemanticCoverage,false);
const wrong=join(d,'wrong');assert.match(cli(['import-pa',alias,wrong,'--target',inf,'--plan'],false),/does not establish requested exact PA target/);assert.ok(!existsSync(wrong));
const correct=join(d,'local-plan');assert.equal(cli(['import-pa',alias,correct,'--local',local,'--target',inf,'--plan']).targetId,inf);
const packet=join(d,'packet');const accepted=cli(['import-pa',alias,packet,'--target',full]);assert.equal(accepted.targetId,full);assert.equal(accepted.newKernelCheck,true);assert.equal(accepted.newStandaloneCheck,true);assert.equal(accepted.newCoverageCredit,false);
const goal=JSON.parse(readFileSync(join(packet,'task.json'),'utf8'))[1],x=goal[2][2],constituent=x[1];assert.equal(identity(constituent,{sugar:true}).key,inf);
const root=['use',accepted.reusableName],right1=['right',goal[1],root],right2=['right',goal[2][1],right1],body=['left',x[2],right2];
const task=join(d,'task.json'),draft=join(d,'draft.json'),linked=join(d,'linked.json'),fresh=join(d,'constituent');
writeFileSync(task,JSON.stringify(['pa',constituent,'?'])+'\n');writeFileSync(draft,JSON.stringify(['pa',constituent,body])+'\n');
assert.equal(cli(['pa-link',task,draft,linked,packet]).kernel,false);
const verified=cli(['verify',task,linked,fresh]);assert.ok(verified.ok&&verified.kernel&&verified.standalone);
const ev=JSON.parse(readFileSync(join(fresh,'evidence.json'),'utf8'));assert.equal(ev.theory,'pa');assert.equal(ev.zeroAxiomDeclarations.length,6);
console.log('PA-only whole packet imported and independently verified, exact prior constituent consumed by a new PA proof; mismatch rejected, no coverage credit.');
