import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',work='.work/arithfunc-coprime-divisors-build/',checked='.work/arithfunc-coprime-divisors-result/',release='.work/fin-functions-release-v156',base='survey/fin-functions-v156/',receiptRel=base+'evidence/arithfunc-coprime-divisors/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const modules=['GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold']
const rows=[['ArithmeticFunction.IsMultiplicative.iff_ne_zero','exactIffNZ'],['ArithmeticFunction.isMultiplicative_one','exactOne']]
for(const f of ['task.json','proof.json','evidence.json','Replay.lean'])copy(receiptRel+f,checked+f)
for(const f of [...modules,'ArithCoprimeDiv']){copy(receiptRel+f+'.lean',work+f+'.lean');if(fs.existsSync(work+f+'.log'))copy(receiptRel+f+'.log',work+f+'.log');else write(receiptRel+f+'.log','')}
copy(receiptRel+'Replay.log',work+'Replay.log')
for(const f of ['arithfunc-coprime-divisors-plan.mjs','arithfunc-coprime-divisors-verify.mjs','arithfunc-coprime-divisors-package.mjs'])copy(base+'generator/'+f,'survey/fin-functions/'+f)
const r=json(out(receiptRel+'evidence.json')),task=json(out(receiptRel+'task.json'))
assert.ok(r.standalone)
for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],hf(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))
const bridge=receiptRel+'ArithCoprimeDiv.lean',cmp=read(out(bridge))
const existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,short]of rows){
 const source=name;assert.ok(!existing.has(source),'already credited '+source)
 const theorem='Peanlib.ArithCoprimeDiv.'+short,fresh=receiptRel+'Fresh_'+short+'.lean',log=receiptRel+'Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem);assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-coprime-zero-unit-and-product-one-components-with-full-native-arbitrary-monoid-multiplicativity',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Multiplicative arithmetic functions over all original inputs\n\nTwo complete literal original Mathlib source theorems, retaining arbitrary universe and supplied MonoidWithZero and complete source hypotheses. Actual new checked PA task includes the four arithmetic laws: injectivity of product over coprime divisors under actual divisor hypotheses and positive first factor, both zero-coprime-unit cases, and the complete implication x*y=1 -> x=y=1. The latter three are genuinely extracted to handle all zero-input multiplicativity and the full indicator-one arithmetic function, using only supplied native monoid laws and complete source quantifiers. Source proofs are zero axioms; independent fresh raw original kernel defeq, typed-let and opaque source theorem exclusion passed. The native finite Cartesian divisor injectivity proof is also recorded in the host as a checked coded lead; its whole raw source type gate is not definitionally equal (quotient fold boundary), so it does NOT receive exact source credit here.\n`)
console.log('PASS exact raw stock multiplicative zero/unit',entries.length,'sha',hf(base+'entries.json'))


