import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',release='.work/fin-functions-release-v154',base='survey/fin-functions-v154/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p),dep=p=>({path:p,sha256:sha(read(pr(p))),axioms:[]})
const receipt='survey/finite-data/prime-set-power-product/scope_prime_set_power_product_finsupp/'
const rows=[['Nat.multiplicative_factorization','ArithFactorization','exactNatFactor','.work/arithfunc-factorization-build/',receipt,['FiniteExact']],["Nat.multiplicative_factorization'",'ArithFactorization','exactNatFactorZero','.work/arithfunc-factorization-build/',receipt,['FiniteExact']],['ArithmeticFunction.IsMultiplicative.multiplicative_factorization','ArithFactorization','exactArithFactor','.work/arithfunc-factorization-build/',receipt,['FiniteExact']]]
const existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,ns,short,work,receiptRel,modules]of rows){
 const source=name;assert.ok(!existing.has(source),'already credited '+source)
 for(const f of ['Replay',...modules])assert.equal(sha(read(pr(receiptRel+f+'.lean'))),sha(read(work+f+'.lean')),f+' immutable source mismatch')
 const r=json(pr(receiptRel+'evidence.json')),task=json(pr(receiptRel+'task.json'));assert.ok(r.standalone)
 for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],sha(read(pr(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))))
 const bridge=base+'host/'+ns+'.lean';copy(bridge,work+ns+'.lean');copy(base+'host/'+ns+'.log',work+ns+'.log')
 const theorem='Peanlib.'+ns+'.'+short,fresh=base+'host/Fresh_'+short+'.lean',log=base+'host/Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const cmp=read(out(bridge)),report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem)
 assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'complete-PA-prime-factorization-graph-prime-divisor-occurrence-coprime-blocks-and-universal-native-multiplicative-fold',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
copy(base+'generator/arithfunc-factorization-package.mjs','survey/fin-functions/arithfunc-factorization-package.mjs')
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Full generic multiplicative prime factorization\n\nAll three complete literal original Mathlib source theorems, including arbitrary universe, supplied CommMonoid or CommMonoidWithZero, entire function and all supplied multiplicativity hypotheses. No arbitrary carrier asserted PA-coded. The required finite arithmetic is from the full checked existing PA prime-factorization bundle: complete prime factor list/product, prime membership, divisor occurrence in arbitrary finite prime products, and valuation/scalar count graph. New zero-axiom native proof derives that distinct prime-power block and the remaining product are coprime by explicit repeated-prime list expansion, nonunit common divisor prime witness, certified occurrence in both blocks and contradiction with deduplicated order/membership. Therefore generic supplied multiplicativity folds over the actual full prime-power factorization list. This proof explicitly reaches the immutable official stock replay, independently rebuilt all existing modules; all fresh whole source-type Kernel.isDefEq and typed-let checks, raw axioms disclosed, and opaque transitive original theorem exclusion passed.\n`)
console.log('PASS exact raw stock general multiplicative prime factorization',entries.length,'sha',hf(base+'entries.json'))

