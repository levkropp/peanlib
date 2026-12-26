import {normalizedTypeForDeclaration,auditExactMode} from './current-validator/tools/scope-coverage.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {join} from 'node:path'
const sha=x=>createHash('sha256').update(x).digest('hex')
const root=process.argv[2], plan=JSON.parse(process.argv[3])
const ledger=JSON.parse(readFileSync(join(root,'scope-evidence-fragment.json'),'utf8'))
for(const entry of ledger.entries){
 const n=entry.source, f=plan[n], c=entry.paCertificate.exact_import
 if(!f)throw Error('missing exact report plan '+n)
 const base=entry.bridgeFile.slice(0,entry.bridgeFile.lastIndexOf('/'))
 const comparison=readFileSync(join(root,entry.bridgeFile),'utf8')
 const freshPath=base+'/'+f+'.lean', reportPath=base+'/'+f+'.audit.txt'
 const fresh=readFileSync(join(root,freshPath),'utf8'),report=readFileSync(join(root,reportPath),'utf8')
 const ty=normalizedTypeForDeclaration(comparison,entry.bridge)
 const deps=JSON.parse(report.split('\n')[0])
 entry.normalizedType=ty;entry.mathlibTypeAxioms=deps
 Object.assign(c,{normalized_type:ty,source_type_axioms:deps,fresh_import_path:freshPath,fresh_import_sha256:sha(fresh),fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(report)})
 auditExactMode(entry,comparison,fresh,report)
 console.log('actual current auditExactMode PASS',n)
}
writeFileSync(join(root,'scope-evidence-fragment.json'),JSON.stringify(ledger,null,2)+'\n')
