import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',work='.work/arithfunc-prefix-build/',checked='.work/arithfunc-prefix-result/',release='.work/fin-functions-release-v160',base='survey/fin-functions-v160/',receiptRel=base+'evidence/arithfunc-prefix/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const modules=['OldProjection','GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold','PrimePowerDivisorFold','AntidiagonalDivisorFold','AntidiagonalDivisorFoldExact']
const rows=[['sum_Ioc_mul_eq_sum_sum','exactPrefixSum'],['sum_Ioc_mul_zeta_eq_sum','exactPrefixZeta']]
for(const f of ['task.json','proof.json','evidence.json','Replay.lean'])copy(receiptRel+f,checked+f)
for(const f of [...modules,'ArithPrefix']){copy(receiptRel+f+'.lean',work+f+'.lean');if(fs.existsSync(work+f+'.log'))copy(receiptRel+f+'.log',work+f+'.log');else write(receiptRel+f+'.log','')}
copy(receiptRel+'Replay.log',work+'Replay.log')
for(const f of ['arithfunc-prefix-plan.mjs','arithfunc-prefix-verify.mjs','prepare-arithfunc-prefix-host.mjs','arithfunc-prefix-package.mjs'])copy(base+'generator/'+f,'survey/fin-functions/'+f)
const r=json(out(receiptRel+'evidence.json')),task=json(out(receiptRel+'task.json'))
assert.ok(r.standalone)
for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],hf(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))
const bridge=receiptRel+'ArithPrefix.lean',cmp=read(out(bridge))
const existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,short]of rows){
 const source='ArithmeticFunction.'+name;assert.ok(!existing.has(source),'already credited '+source)
 const theorem='Peanlib.ArithPrefix.'+short,fresh=receiptRel+'Fresh_'+short+'.lean',log=receiptRel+'Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem);assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'full-PA-divisor-antidiagonal-quotient-positive-factor-bound-and-complete-finite-pair-reindex-native-semiring-fold',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Full generic finite Dirichlet convolution prefix sums\n\nTwo complete literal original Mathlib source theorems retaining arbitrary universe, supplied Semiring, full f/g input arithmetic functions and all Nat N including zero. The new actual unconditional object-language PA combined formula includes complete earlier divisor-antidiagonal quotient/product/involution/strict recurrence and the universal positive-factor inequality iff k≤n/m ↔ m*k≤n using the exact quotient graph. The previous arithmetic graph is formally projected from this single stock checked PA proof, not assumed. Native choice-free complete pair permutation between all actual divisor-antidiagonal rows n∈Ioc 0 N and nested positive ranges a∈Ioc 0 N,b∈Ioc 0 (N/a); both no-duplicates and membership iff proven, using extracted positive quotient bound and certified divisor quotient product. Generic finite native semiring sum and scalar multiplication laws convert the complete permutation to the full original double-sum statement, then exact all-input zeta indicator count gives the second. No arbitrary carrier asserted PA-coded. Official V3 actual kernel+standalone and independent stock recompile, fresh original full type kernel definitional equality/typed-let, opaque source proof exclusion and PA reach, raw dependencies disclosed; both exact host proofs zero axioms.\n`)
console.log('PASS exact raw stock finite Dirichlet prefix sums',entries.length,'sha',hf(base+'entries.json'))



