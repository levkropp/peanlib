import {auditExactMode,normalizedTypeForDeclaration,supplementalCoverage} from './validator-6ae4dd23/tools/scope-coverage.mjs'
import {readFileSync,writeFileSync,cpSync,mkdirSync} from 'node:fs'
import {createHash} from 'node:crypto'
const root='release-parity-unit-cut',ledger=JSON.parse(readFileSync(root+'/scope-evidence-fragment.json','utf8'))
for(const r of ledger.entries){
 const x=r.paCertificate.exact_import,c=readFileSync(root+'/'+x.comparison_path,'utf8'),f=readFileSync(root+'/'+x.fresh_import_path,'utf8')
 const report=x.fresh_import_report_path?readFileSync(root+'/'+x.fresh_import_report_path,'utf8'):undefined
 if(r.normalized){r.normalizedType=normalizedTypeForDeclaration(c,r.bridge);x.normalized_type=r.normalizedType}
 auditExactMode(r,c,f,report);console.log('actual public 6ae4dd23 auditExactMode PASS',r.source)
}
writeFileSync(root+'/scope-evidence-fragment.json',JSON.stringify(ledger,null,2)+'\n')
const manifest=JSON.parse(readFileSync('catalog-manifest-6ae4dd23.json','utf8')),files=new Map()
for(const slug of ['Data','Algebra']){
 const data=readFileSync('catalog-'+slug+'-6ae4dd23.js','utf8')
 if(createHash('sha256').update(data).digest('hex')!==manifest.chunks[slug])throw Error(slug+' catalog hash mismatch')
 const [,rows]=JSON.parse('['+data.slice('globalThis.PeanlibIndex.add('.length,-2)+']')
 for(const [path,blob,imports,decls] of rows)files.set(path,{path,blob,imports,decls})
}
mkdirSync('validator-6ae4dd23/survey',{recursive:true});cpSync(root+'/survey','validator-6ae4dd23/survey',{recursive:true})
const v=supplementalCoverage({manifest,files},new Map(),new Map(),ledger);if(v.exact.length!==5||v.pending.length)throw Error('coverage mismatch')
console.log('current full supplementalCoverage PASS (exact pinned Data + Algebra catalog hashes; receipt reconstruction)',v.exact.map(x=>x.name).join(', '))
