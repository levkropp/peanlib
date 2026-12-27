// Candidate v0.0.4 transport only, no new logical rule or receipt schema.
import {createHash,timingSafeEqual} from 'node:crypto';
import {deflateRawSync,inflateRawSync,brotliCompressSync,brotliDecompressSync,constants} from 'node:zlib';
import {openSync,closeSync,fstatSync,readSync,writeFileSync,fsyncSync,mkdtempSync,linkSync,rmSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
const MAGIC=Buffer.from([0x50,0x4e,0x43,0x34,13,10,26,10]);
export const HEADER_BYTES=56,MAX_RAW=64*1024*1024,MAX_PACKED=MAX_RAW+1024*1024+HEADER_BYTES;
export const formatVersion=1;
const digest=x=>createHash('sha256').update(x).digest();
export const sha256=x=>digest(x).toString('hex');
const validSHA=sha=>typeof sha==='string'&&/^[a-f0-9]{64}$/.test(sha);
function fail(msg){throw Error('compressed proof: '+msg);}
export function requireSHA(sha){if(!validSHA(sha))fail('expected exactly 64 lowercase hexadecimal SHA-256 digits');return sha;}
// Read at most the declared bounded file size. No unbounded read after a stat/read race.
export function readBounded(file,limit){const fd=openSync(file,'r');try{const st=fstatSync(fd);if(!st.isFile()||!Number.isSafeInteger(st.size)||st.size<0||st.size>limit)fail('not a bounded regular file');const raw=Buffer.alloc(st.size);let pos=0;while(pos<raw.length){const n=readSync(fd,raw,pos,raw.length-pos,null);if(!n)fail('file shrank while reading');pos+=n;}if(readSync(fd,Buffer.alloc(1),0,1,null)!==0)fail('file grew while reading');return raw;}finally{closeSync(fd);}}
// Atomically publish a complete output without overwriting an existing path. Temp directory on same filesystem.
export function writeExclusiveAtomic(path,bytes){const dst=resolve(path),tempDir=mkdtempSync(join(dirname(dst),'.peanis-compress-')),tmp=join(tempDir,'payload');try{const fd=openSync(tmp,'wx',0o600);try{writeFileSync(fd,bytes);fsyncSync(fd);}finally{closeSync(fd);}linkSync(tmp,dst);}finally{rmSync(tempDir,{recursive:true,force:true});}}
const brotli=x=>brotliCompressSync(x,{params:{[constants.BROTLI_PARAM_QUALITY]:9}});
const deflate=x=>deflateRawSync(x,{level:9});
function decodeBody(payload,expected,codec){const fn=codec===0?inflateRawSync:brotliDecompressSync;const {buffer,engine}=fn(payload,{maxOutputLength:Math.max(1,expected),info:true});if(engine.bytesWritten!==payload.length)fail('trailing compressed data');if(buffer.length!==expected)fail('decoded length mismatch');return buffer;}
// Production format accepts only raw DEFLATE (0) and raw Brotli (2).
// Experimental token codec 1 was benchmark-only and has no production decoder here.
export function pack(raw,mode='auto'){if(!Buffer.isBuffer(raw)||raw.length>MAX_RAW)fail('input type or bound');if(!['auto','raw','brotli'].includes(mode))fail('unknown mode');let codec=mode==='raw'?0:2,body=codec===0?deflate(raw):brotli(raw);if(mode==='auto'){const r=deflate(raw);if(r.length<=body.length){codec=0;body=r;}}if(body.length>MAX_PACKED-HEADER_BYTES)fail('packed bound');const h=Buffer.alloc(HEADER_BYTES);MAGIC.copy(h);h[8]=formatVersion;h[9]=codec;h.writeUInt32LE(raw.length,12);h.writeUInt32LE(raw.length,16);h.writeUInt32LE(body.length,20);digest(raw).copy(h,24);const out=Buffer.concat([h,body]);if(!unpack(out,sha256(raw)).equals(raw))fail('producer byte roundtrip failed');return out;}
export function unpack(wire,expectedSHA256,maxRaw=MAX_RAW){requireSHA(expectedSHA256);if(!Buffer.isBuffer(wire)||wire.length<HEADER_BYTES||wire.length>MAX_PACKED)fail('header or packed bound');if(!wire.subarray(0,8).equals(MAGIC)||wire[8]!==formatVersion||![0,2].includes(wire[9])||wire[10]!==0||wire[11]!==0)fail('magic, version, codec or flags');if(!Number.isSafeInteger(maxRaw)||maxRaw<0||maxRaw>MAX_RAW)fail('caller bound');const rawLen=wire.readUInt32LE(12),midLen=wire.readUInt32LE(16),bodyLen=wire.readUInt32LE(20);if(rawLen>maxRaw||midLen!==rawLen||bodyLen!==wire.length-HEADER_BYTES)fail('declared lengths');const expected=Buffer.from(expectedSHA256,'hex'),embedded=wire.subarray(24,56);if(!timingSafeEqual(expected,embedded))fail('external proof SHA mismatch');const raw=decodeBody(wire.subarray(HEADER_BYTES),rawLen,wire[9]);if(!timingSafeEqual(digest(raw),expected))fail('decoded proof SHA mismatch');return raw;}
export function metadata(raw,wire){return {ok:true,storageFormat:'peanis/compressed-proof/v1',formatVersion,codec:wire[9]===0?'deflate':'brotli',proofSHA256:sha256(raw),packedSHA256:sha256(wire),uncompressedBytes:raw.length,packedBytes:wire.length};}
