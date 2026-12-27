import fs from 'node:fs';import path from 'node:path';import crypto from 'node:crypto';
const root=process.argv[2],out=process.argv[3]??'.';if(!root)throw Error('Provide immutable published Peanlib source root');
const hash=s=>crypto.createHash('sha256').update(s).digest('hex'),rows=[];
for(const [key,rel] of [['Product','survey/nnrat-complete-v3/evidence/nnratop_f8dbe0e8276dba11'],['Cross','survey/rat-normalize/receipts/rat_norm_cross_iff'],['Add','survey/nnrat-complete-v7/evidence/ratnnadd_5c9d74617d57e580']]){
 const old=path.join(root,rel);
 for(const a of ['Replay.lean','Arithmetic.lean']){
  const b='Cloud'+key+a,raw=fs.readFileSync(path.join(old,a),'utf8').replace(/\r\n/g,'\n');
  const s=raw.replace(/\bPeanisMeta\b/g,'Cloud'+key+'Meta').replace(/\bPeanis\b/g,'Cloud'+key+'Kernel').replace(/\bReplay\b/g,'Cloud'+key+'Replay').replaceAll('Peanlib.Arithmetic','Cloud'+key+'Arithmetic');
  fs.writeFileSync(path.join(out,b),s);rows.push({source:rel+'/'+a,sha256:hash(raw),renamed:b,renamedSha256:hash(s)});
 }
}
console.log(JSON.stringify(rows,null,2));
