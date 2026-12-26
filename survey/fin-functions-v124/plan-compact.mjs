import assert from 'node:assert/strict';
import {json,pretty,save,sha} from '../../tools/environment.mjs';

const FORMAT='peanlib-fin-plans-shared-v1';
const own=(x,k)=>Object.hasOwn(x,k);
const object=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const plainKeys=x=>{if(!object(x))throw Error('plan field must be a JSON object');return Object.keys(x)};
const sameKeys=(a,b)=>a.length===b.length&&a.every((k,i)=>k===b[i]);
const clone=x=>structuredClone(x);

// Legacy arrays are passed through exactly as before. The compact form restores independent
// JSON values per row in the original insertion order, and authenticates the entire expanded
// JSON byte stream before any prover/stock Lean work can start.
export function expandPlan(input){
  if(Array.isArray(input))return input;
  if(!object(input)||input.format!==FORMAT||!Array.isArray(input.rowKeyOrder)||!Array.isArray(input.varying))
    throw Error('unknown compact finite plan format');
  const keys=input.rowKeyOrder,shared=plainKeys(input.shared);
  if(!Number.isSafeInteger(input.count)||input.count<1||input.count!==input.varying.length
      ||keys.some(k=>typeof k!=='string')||new Set(keys).size!==keys.length
      ||!/^[0-9a-f]{64}$/.test(input.expandedSHA256??''))
    throw Error('malformed compact finite plan metadata');
  if(!shared.every(k=>keys.includes(k)))throw Error('compact plan includes unknown shared keys');
  const result=input.varying.map(v=>{
    const varying=plainKeys(v);
    if(varying.some(k=>!keys.includes(k)||own(input.shared,k))
        ||keys.some(k=>!own(v,k)&&!own(input.shared,k)))
      throw Error('compact plan field partition mismatch');
    return Object.fromEntries(keys.map(k=>[k,clone(own(input.shared,k)?input.shared[k]:v[k])]));
  });
  if(sha(JSON.stringify(result))!==input.expandedSHA256)throw Error('expanded finite plan byte hash mismatch');
  return result;
}
export function compactPlan(rows){
  if(!Array.isArray(rows)||rows.length===0)throw Error('compact plan requires nonempty JSON rows');
  const keys=plainKeys(rows[0]);
  for(const r of rows){if(!sameKeys(keys,plainKeys(r)))throw Error('compact plan rows must have identical key order');if(keys.some(k=>r[k]===undefined))throw Error('undefined plan values are not JSON')}
  const sharedKeys=keys.filter(k=>{
    const first=rows[0][k],encoded=JSON.stringify(first);
    return rows.every(r=>r[k]===first||JSON.stringify(r[k])===encoded);
  });
  const sharedSet=new Set(sharedKeys),shared=Object.fromEntries(sharedKeys.map(k=>[k,rows[0][k]]));
  const varying=rows.map(r=>Object.fromEntries(keys.filter(k=>!sharedSet.has(k)).map(k=>[k,r[k]])));
  const original=JSON.stringify(rows),compact={format:FORMAT,count:rows.length,rowKeyOrder:keys,shared,varying,expandedSHA256:sha(original)};
  // Check after real JSON serialization, not on shared object references in the writer.
  assert.equal(JSON.stringify(expandPlan(JSON.parse(JSON.stringify(compact)))),original,'compact plan expansion must preserve every input byte');
  return compact;
}
export const loadPlan=filename=>expandPlan(json(filename));
export function saveCompactPlan(filename,rows){
  const compact=compactPlan(rows);save(filename,pretty(compact));
  return compact;
}
