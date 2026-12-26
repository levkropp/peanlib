import assert from 'node:assert/strict'

// Pure planning/log validation. Does not authorize any proof or replace the
// actual fresh imports. Existing credited source hashes remain immutable.
export function planTypeProbe({requested,host,sources,existing,baseComparison,head,probeBlocks}){
 assert.ok(Array.isArray(sources)&&new Set(sources).size===sources.length,'Duplicate selected source')
 assert.ok(existing instanceof Set)
 const inline=requested===true&&/^\s*import\s+/.test(host)&&sources.every(n=>!existing.has(n))
 const probe=head+probeBlocks
 if(!inline)return {inline,comparison:baseComparison,probe}
 const a=head.indexOf('open Lean Meta Elab Command\n'),b=head.indexOf('partial def peanlibSourceOccurs')
 assert.ok(a>=0&&b>a,'Unknown classification preamble')
 const preamble=head.slice(a,b)
 return {inline,comparison:'import Lean.Util.CollectAxioms\n'+baseComparison+'\n'+preamble+probeBlocks,probe}
}

export function observedProbeLog(plan,portLog,ordinaryPortLog,separateProbeLog){
 if(plan.inline){
  assert.equal(separateProbeLog,undefined,'Inline classification must not accept independent claimed probe log')
  assert.ok(portLog.startsWith(ordinaryPortLog),'GroupedPort clean theorem axiom audit differs')
  return portLog.slice(ordinaryPortLog.length)
 }
 assert.equal(portLog,ordinaryPortLog,'GroupedPort clean theorem axiom audit differs')
 assert.equal(typeof separateProbeLog,'string','Independent probe missing')
 return separateProbeLog
}

export function parseObservedDeps(probeLog,proofNames,expectedLog){
 assert.ok(Array.isArray(proofNames)&&new Set(proofNames).size===proofNames.length,'Duplicate saved proof name')
 const lines=probeLog.trimEnd().split('\n')
 assert.equal(lines.length,proofNames.length*2,'Incomplete observed source type dependency rows')
 return proofNames.map((proof,i)=>{
  assert.equal(lines[2*i+1]+'\n',expectedLog([proof]),'Saved axiom audit wrong proof identity')
  const raw=JSON.parse(lines[2*i])
  assert.ok(Array.isArray(raw)&&raw.every(a=>typeof a==='string'&&a.length>0)&&new Set(raw).size===raw.length,'Invalid observed raw dependency list')
  return raw
 })
}
