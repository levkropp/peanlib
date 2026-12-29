// Proposed PA-only alias registry. A named proof basis is not a Mathlib source
// assertion. Imports still run the ordinary pinned checker and standalone replay.
import assert from 'node:assert/strict'
import {existsSync,readFileSync} from 'node:fs'
import {join} from 'node:path'
import {sha} from './pa-core-identity.mjs'
export const paOnlyPath='sources/pa-only-evidence.json'
const pathRE=/^survey\/(?:[A-Za-z0-9_-]+\/)*[A-Za-z0-9_-]+$/
const nameRE=/^pa_only_[a-z0-9_]+$/
const digestRE=/^[a-f0-9]{64}$/
const targetRE=/^pa:[a-f0-9]{64}$/
export function validatePAOnlyRegistry(reg,forbidden=new Set()){
  assert.deepEqual(Object.keys(reg).sort(),['entries','schemaVersion'].sort())
  assert.equal(reg.schemaVersion,1);assert.ok(Array.isArray(reg.entries))
  const out=new Map()
  for(const row of reg.entries){
    assert.deepEqual(Object.keys(row).sort(),['alias','directory','sha256','targetId','countsTowardExactCoverage','countsTowardSemanticCoverage'].sort())
    assert.match(row.alias,nameRE);assert.ok(!out.has(row.alias)&&!forbidden.has(row.alias),'Duplicate or colliding PA-only alias')
    assert.match(row.directory,pathRE);assert.match(row.targetId,targetRE)
    assert.equal(row.countsTowardExactCoverage,false);assert.equal(row.countsTowardSemanticCoverage,false)
    assert.deepEqual(Object.keys(row.sha256).sort(),['task','proof','replay','emit'].sort())
    for(const h of Object.values(row.sha256))assert.match(h,digestRE)
    out.set(row.alias,{alias:row.alias,taskPath:row.directory+'/task.json',proofPath:row.directory+'/proof.json',replayPath:row.directory+'/Replay.lean',evidencePath:row.directory+'/evidence.json',sha256:row.sha256,targetId:row.targetId})
  }
  return out
}
export function loadPAOnlyRegistry(root,forbidden=new Set()){
  const path=join(root,paOnlyPath)
  return validatePAOnlyRegistry(existsSync(path)?JSON.parse(readFileSync(path,'utf8')):{schemaVersion:1,entries:[]},forbidden)
}
export function paOnlyFingerprint(root){
  const p=join(root,paOnlyPath);return existsSync(p)?sha(readFileSync(p)):null
}

// Research selectors are case-insensitive. A proof-packet alias may not shadow
// any canonical/source or research alias even when one of those is still open.
export function researchNames(json){
  return new Set(json('sources/landmarks.json').rows.flatMap(r=>[r.id,r.title,'landmark:'+r.id,...(r.names??[])]).filter(x=>typeof x==='string').map(x=>x.trim().toLowerCase()))
}
export function forbiddenPAOnlyAliases(json){
  const names=researchNames(json);
  for(const r of json('pa.json'))names.add(r[0].toLowerCase());
  for(const r of json('sources/comparisons.json').declarations)names.add(r.name.toLowerCase());
  for(const r of json('sources/scope-evidence.json').entries)names.add(r.source.toLowerCase());
  for(const r of json('sources/semantic-evidence.json').entries)names.add(json(r.path).source.toLowerCase());
  return names;
}
