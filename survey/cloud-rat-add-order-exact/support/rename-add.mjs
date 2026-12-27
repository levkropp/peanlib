import fs from 'node:fs';import path from 'node:path';import crypto from 'node:crypto';import assert from 'node:assert/strict';
const old=process.argv[2],out=process.argv[3]??'.';if(!old)throw Error('Provide the immutable published addition source directory');
const hash=s=>crypto.createHash('sha256').update(s).digest('hex'),rows=[];
for(const [a,b] of [['Replay.lean','CloudAddReplay.lean'],['Arithmetic.lean','CloudAddArithmetic.lean']]){
 const raw=fs.readFileSync(path.join(old,a),'utf8').replace(/\r\n/g,'\n');
 const s=raw.replace(/\bPeanisMeta\b/g,'CloudAddMeta').replace(/\bPeanis\b/g,'CloudAddKernel').replace(/\bReplay\b/g,'CloudAddReplay').replaceAll('Peanlib.Arithmetic','CloudAddArithmetic');
 fs.writeFileSync(path.join(out,b),s);rows.push({file:a,sha256:hash(raw),renamed:b,renamedSha256:hash(s)});
}
console.log(JSON.stringify(rows,null,2));
