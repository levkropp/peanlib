import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',release='.work/fin-functions-release-v153',base='survey/fin-functions-v153/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p),dep=p=>({path:p,sha256:sha(read(pr(p))),axioms:[]})
const divReceipt='survey/fin-functions-v151/evidence/antidiagonal-divisor-fold/',sqReceipt='survey/finite-data/squarefree-laws/scope_squarefree_laws_cop/'
const rows=[['map_div_of_coprime','ArithMult','exactMapDiv','.work/arithfunc-convolution-build/',divReceipt,['GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold','PrimePowerDivisorFold','AntidiagonalDivisorFold','AntidiagonalDivisorFoldExact']],['eq_zero_of_squarefree_of_dvd_eq_zero','ArithSquarefree','exactZeroDvd','.work/arithfunc-squarefree-build/',sqReceipt,['FiniteExact']]]
const existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,ns,short,work,receiptRel,modules]of rows){
 const source='ArithmeticFunction.IsMultiplicative.'+name;assert.ok(!existing.has(source),'already credited '+source)
 for(const f of ['Replay',...modules])assert.equal(sha(read(pr(receiptRel+f+'.lean'))),sha(read(work+f+'.lean')),f+' immutable source mismatch')
 const r=json(pr(receiptRel+'evidence.json')),task=json(pr(receiptRel+'task.json'));assert.ok(r.standalone)
 for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],sha(read(pr(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))))
 const bridge=base+'host/'+ns+'.lean';copy(bridge,work+ns+'.lean');copy(base+'host/'+ns+'.log',work+ns+'.log')
 const theorem='Peanlib.'+ns+'.'+short,fresh=base+'host/Fresh_'+short+'.lean',log=base+'host/Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const cmp=read(out(bridge)),report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem)
 assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'arithmetic-function-native-multiplicativity-under-PA-divisor-quotient-or-squarefree-coprimality',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
copy(base+'generator/arithfunc-multiplicative-package.mjs','survey/fin-functions/arithfunc-multiplicative-package.mjs')
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Multiplicative arithmetic functions: quotient and squarefree zero transport\n\nBoth complete literal original Mathlib generic carrier theorems (no specialization), arbitrary supplied GroupWithZero/MonoidWithZero and entire multiplicativity hypotheses preserved. Map division follows the explicitly PA-certified exact quotient product theorem, using only group axioms rather than nonconstructive Mathlib generic division theorem; squarefree zero transport extracts the fully PA-certified coprime-of-squarefree-product theorem and supplied monoid zero law. Existing official checked receipts and existing source helper modules independently rebuilt and held immutable. Each source gate has opaque-inclusive original theorem proof exclusion, actual PA reach, fresh full raw kernel definitional equality and typed-let; proofs have zero axioms. Separate source host import sessions keep the two immutable Replay modules isolated.\n`)
console.log('PASS exact raw stock multiplicative quotient/squarefree',entries.length,'sha',hf(base+'entries.json'))
