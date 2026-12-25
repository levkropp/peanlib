import {readFileSync,writeFileSync} from 'node:fs';
import {reportReplay,serialize,standaloneSource} from '../peanlib-public/tools/records.mjs';
const [id,task,proof,raw,replay,verify,log,receipt]=process.argv.slice(2);
const read=f=>readFileSync(f,'utf8');
const rawSource=read(raw);
if (read(replay)!==standaloneSource(rawSource)) throw Error('stale standalone source');
const out=reportReplay(id,read(task),read(proof),rawSource,read(replay),JSON.parse(read(verify)),read(log));
writeFileSync(receipt,serialize(out));
