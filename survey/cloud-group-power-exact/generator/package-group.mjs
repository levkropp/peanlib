import fs from 'node:fs';
import crypto from 'node:crypto'
import {json,read,sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const [mode,freshFile,...picks]=process.argv.slice(2);
const base='survey/cloud-group-power-exact',host=base+'/host';
const prior=json('sources/scope-evidence.json').entries.find(x=>x.source==='Left.one_le_pow_of_le');
const done=new Set([...json('sources/comparisons.json').declarations.map(x=>x.name),...json('sources/scope-evidence.json').entries.map(x=>x.source)]);
const sourceFile=host+'/GroupPowerPort.lean';
const ftext=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n');
const rawHash=p=>sha(fs.readFileSync(p));
const deps=new Map(ftext(host+'/RawTypeAudit.log').trim().split('\n').filter(x=>x.startsWith('["')).map(JSON.parse));
const rows=JSON.parse(ftext('cases.json')).filter(x=>picks.includes(x.source));
if(rows.length!==picks.length)throw Error('missing candidates');
const existingSupport='survey/cloud-pow-order-exact/host/PowOrderPort.lean';
const support=[...prior.bridgeDependencies,...[existingSupport,'survey/cloud-pow-order-residual-exact/host/PowOrderResidual.lean','survey/cloud-signed-power-exact-int_cast_npow/evidence/GraphHost.lean'].map(path=>({path,sha256:sha(read(path)),axioms:[]}))];
const fresh=host+'/'+freshFile+'.lean',log=host+'/'+freshFile+'.stock.log';
const actual=ftext(log).trim().split('\n');
const entries=[];
for(const r of rows){
 const {source,theorem}=r;if(done.has(source))throw Error('duplicate '+source);
 const ds=deps.get(source),norm=ds.length!==0;
 if(norm!==(mode==='Normalized'))throw Error('mode mismatch');
 const ax="'"+theorem+"' does not depend on any axioms",i=actual.indexOf(ax);
 if(i<1||JSON.stringify(ds)!==JSON.stringify(JSON.parse(actual[i-1])))throw Error('missing actual fresh proof '+source);
 const x={theorem,comparison_path:sourceFile,comparison_sha256:sha(ftext(sourceFile)),fresh_import_path:fresh,fresh_import_sha256:sha(ftext(fresh)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:ds,fresh_check_kind:norm?'kernel_defeq_typed_let':'raw_source_declaration'};
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:ds,encodingRoute:'group-natural-signed-power-pa-finite-invariant',arithmeticStatement:prior.arithmeticStatement,bridge:theorem,bridgeFile:sourceFile,bridgeSHA256:sha(ftext(sourceFile)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:support,paCertificate:{...prior.paCertificate,exact_import:x}};
 const report=host+'/ExactImport-'+source.replaceAll('.','_').replaceAll("'",'_prime')+'.log';
 fs.writeFileSync(report,actual[i-1]+'\n'+actual[i]+'\n');
 if(norm){
  x.normalized=true;x.normalized_type=normalizedTypeForDeclaration(ftext(sourceFile),theorem);x.fresh_import_report_path=report;x.fresh_import_report_sha256=sha(ftext(report));
  entry.normalized=true;entry.normalizedType=x.normalized_type
 }
 auditExactMode(entry,ftext(sourceFile),ftext(fresh),norm?ftext(report):undefined);
 entries.push(entry)
}
const path=base+'/entries-'+freshFile+'.json';fs.writeFileSync(path,JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
console.log(JSON.stringify({verified:entries.length,sources:entries.map(e=>e.source),path,sha:rawHash(path),support}))
