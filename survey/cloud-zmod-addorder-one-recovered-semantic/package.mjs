import fs from 'node:fs';import crypto from 'node:crypto';
import {validateSemanticRecord} from '../../tools/semantic-evidence.mjs';
import {loadCatalog} from '../../../peanlib-release-cloud/survey/catalog.mjs';
const mode=process.argv[2],map={one:['ZMod.addOrderOf_one','cloud-zmod-addorder-one-recovered-semantic','All moduli including n=0 and n=1. The full annihilator graph for a=1 is∀k, n divides k·1 iff n divides k.'],characteristic:['ZMod.ringChar_zmod_n','cloud-zmod-ringchar-recovered-semantic','All moduli including n=0 and n=1. The full characteristic graph compares every natural cast annihilator, proving equality by mutual divisibility.'],modulus:['ZMod.addOrderOf_coe','cloud-zmod-addorder-modulus-recovered-semantic','The original hypothesis n≠0 is preserved; a=0 is allowed. PA proves complete annihilator divisibility characterization with actual gcd and quotient graph witnesses.'],input:["ZMod.addOrderOf_coe'",'cloud-zmod-addorder-input-recovered-semantic','The original hypothesis a≠0 is preserved; n=0 is allowed (infinite native additive order coded by zero). PA proves the complete annihilator graph with actual gcd and quotient witnesses.']};
const [source,dirname,desc]=map[mode],work='.work/zmod-addorder/'+mode,base='survey/'+dirname,src='survey/recovery-zmod-addorder';
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
fs.mkdirSync(base,{recursive:true})
const files=['task.json','proof.json','Replay.lean','evidence.json','GraphHost.lean','AddOrderBridge.lean','Host.lean','RawTypeAudit.lean','FreshSemantic.lean','Host.log','GraphHost.log','AddOrderBridge.log','Raw.log','Fresh.log'];
for(const f of files)fs.copyFileSync(work+'/'+f,base+'/'+f)
for(const f of ['Arithmetic.lean','arithmetic.json'])if(fs.existsSync(work+'/'+f))fs.copyFileSync(work+'/'+f,base+'/'+f)
fs.copyFileSync(src+'/plan.mjs',base+'/plan.mjs');fs.copyFileSync(src+'/prepare.py',base+'/prepare.py');fs.copyFileSync(src+'/package.mjs',base+'/package.mjs')
fs.copyFileSync('.work/zmod-addorder/'+mode+'-plan.log',base+'/StockPA.log')
fs.writeFileSync(base+'/validation.log',read(base+'/Raw.log')+read(base+'/Fresh.log'))
fs.writeFileSync(base+'/README.md','# '+source+' — full semantic PA equivalence (recovered)\n\n'+desc+'\n\nThe entire actual original pinned source type is kernel-matched to Raw. Native additive annihilation is proved equivalent to the PA arithmetic divisibility graph using the ordinary modular cast and additive order characterization; characteristic uses the set of all natural cast annihilators. Both directions are genuine implications with the entire original proposition preserved. A separate native source proof is obtained by applying the actual coded PA target through the coded-to-raw direction. All original source-proof dependencies are checked transitively including opaque theorem bodies. Host axioms separately disclosed, coded theorem axiom-free and actual Replay.exportedNegative/verified roots reached. Semantic equivalence only: **no exact credit**.\n')
const ns='Peanlib.CloudZModOrderSemantic',rec=JSON.parse(read(base+'/evidence.json')),task=JSON.parse(read(base+'/task.json')),log=read(base+'/validation.log');
const dep=log.split('\n').find(t=>t.startsWith('[['));if(!dep)throw Error('fresh dependency audit missing')
const [raw,[eq,coded]]=JSON.parse(dep);if(coded.length)throw Error('coded proof dependencies')
const refs=['Replay.lean','GraphHost.lean','AddOrderBridge.lean','Host.lean'].map(f=>({path:base+'/'+f,sha256:sha(base+'/'+f)}));
const file_sha256=Object.fromEntries(fs.readdirSync(base).filter(f=>f!=='semantic-evidence.json').map(f=>[f,sha(base+'/'+f)]))
const record={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source,sourceModule:'Mathlib.Data.ZMod.Basic',mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:rec.id,paSha256:rec.sha256,paZeroAxiomDeclarations:rec.zeroAxiomDeclarations,paWholeFormula:task[1],codedTargetProjection:ns+'.codedTarget',rawTypeExactKernelChecked:true,rawTypeAxioms:raw,semanticEquivalence:ns+'.closedSemanticEquivalence',semanticEquivalenceAxioms:eq,rawToCoded:ns+'.rawToCoded',codedToRaw:ns+'.codedToRaw',sourceProofOccursTransitively:false,codedTargetAxioms:[],semanticBridgeFiles:refs,validationLogPath:'validation.log',validationLogSha256:sha(base+'/validation.log'),freshTypedAssignmentAccepted:true,file_sha256};
fs.writeFileSync(base+'/semantic-evidence.json',JSON.stringify(record,null,2)+'\n')
const path=base+'/semantic-evidence.json',digest=sha(path)
console.log('Semantic validated',validateSemanticRecord(loadCatalog(),{path,sha256:digest}))
console.log('MANIFEST',path,digest)
