// Copy pinned published generator sources without modifying their contents.
import {readFileSync,writeFileSync,mkdirSync}from'node:fs';
import {resolve}from'node:path';
import {createHash}from'node:crypto';
const root=process.cwd(),source=resolve(root,'survey/checked-prime-primitive-root-cohort/generator'),dest=resolve(root,'.work');
const expected={'prime-cyclic-period-helpers.mjs':'ddd6c6387a60aa1e75517b2aadb33d8cba122d18c9483a83e28ef47a8d750343','prime-cyclic-flt-helpers.mjs':'d99bf0265bd6d8d2e137158863491a93d75d32809358d6a3986530ba52b27e6b'};
mkdirSync(dest,{recursive:true});for(const [file,digest] of Object.entries(expected)){const bytes=readFileSync(resolve(source,file));const actual=createHash('sha256').update(bytes).digest('hex');if(actual!==digest)throw Error('published arithmetic helper hash mismatch '+file);writeFileSync(resolve(dest,file),bytes);console.log('pinned helper',file,digest)}
