import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',work='.work/arithfunc-convolution-build/',checked='.work/anti-divisor-fold-checked/',release='.work/fin-functions-release-v152',base='survey/fin-functions-v152/',receiptRel='survey/fin-functions-v151/evidence/antidiagonal-divisor-fold/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p),dep=p=>({path:p,sha256:sha(read(pr(p))),axioms:[]})
const modules=['GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold','PrimePowerDivisorFold','AntidiagonalDivisorFold','AntidiagonalDivisorFoldExact']
const rows=[['coe_zeta_smul_apply','exactCoeSmul'],['sum_divisorsAntidiagonal_eq_sum_divisors','exactConditional'],['coe_zeta_mul_apply','exactCoeLeft'],['coe_mul_zeta_apply','exactCoeRight'],['zeta_mul_apply','exactNatLeft'],['mul_zeta_apply','exactNatRight'],['mul_apply_one','exactMulOne']]
for(const f of ['task.json','proof.json','evidence.json','Replay.lean'])assert.equal(sha(read(pr(receiptRel+f))),sha(read(checked+f)),f+' immutable receipt mismatch')
for(const f of modules)assert.equal(sha(read(pr(receiptRel+f+'.lean'))),sha(read('.work/anti-divisor-fold-build/'+f+'.lean')),f+' immutable host mismatch')
const r=json(pr(receiptRel+'evidence.json')),task=json(pr(receiptRel+'task.json'))
assert.ok(r.standalone)
for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],sha(read(pr(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))))
const bridge=base+'host/ArithConvolution.lean';copy(bridge,work+'ArithConvolution.lean');copy(base+'host/ArithConvolution.log',work+'ArithConvolution.log');copy(base+'generator/arithfunc-convolution-package.mjs','survey/fin-functions/arithfunc-convolution-package.mjs')
const cmp=read(out(bridge)),existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,short]of rows){
 const source='ArithmeticFunction.'+name
 assert.ok(!existing.has(source),'already credited '+source)
 const theorem='Peanlib.ArithConvolution.'+short,fresh=base+'host/Fresh_'+short+'.lean',log=base+'host/Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem)
 assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'dirichlet-convolution-PA-complete-divisor-antidiagonal-reciprocal-permutation-and-original-generic-finite-fold',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c}
 auditExactMode(e,cmp,ft,report);entries.push(e)
}
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Dirichlet convolution finite divisor folds\n\nSeven complete literal original Mathlib source declarations, including both arbitrary semiring scalar convolution sides and arbitrary action on a supplied additive commutative monoid. The native carriers are fully preserved as definitionally equal ZeroHom types (the natural zero instance is explicitly normalized), as are all arbitrary supplied algebra structures and original function arguments. No generic carrier itself is asserted PA-coded. The underlying finite arithmetic graph is genuine PA-certified: complete divisor antidiagonal enumeration, quotient reciprocity/involution/strictness and their necessary finite permutation law are extracted from the immutable published v151 official stock receipt. The fresh native host proof rebuilds the actual divisor-index folds and uses supplied one/action identities; no original source theorem proof dependency, including opaque values. The existing receipt and support modules are referenced by exact published file hashes, not duplicated.\n`)
console.log('PASS exact raw stock Dirichlet convolution',entries.length,'sha',hf(base+'entries.json'))
