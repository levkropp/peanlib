import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs'
const root='C:/Users/Med/peanlib',work='.work/arithfunc-squarefree-mu-build/',checked='.work/arithfunc-squarefree-mu-result/',release='.work/fin-functions-release-v159',base='survey/fin-functions-v159/',receiptRel=base+'evidence/arithfunc-squarefree-mu/'
const out=p=>path.join(release,p),read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const modules=['PriorProjection','MuProjection','OldProjection','FiniteExact','ArithFactorization','ArithLcm','ArithPrimeFold','ExpansionSupport','ArithExpansion','MuNativeExact']
const rows=[['prodPrimeFactors_one_sub_of_squarefree','exactOneSub']]
for(const f of ['task.json','proof.json','evidence.json','Replay.lean'])copy(receiptRel+f,checked+f)
for(const f of [...modules,'ArithMu']){copy(receiptRel+f+'.lean',work+f+'.lean');if(fs.existsSync(work+f+'.log'))copy(receiptRel+f+'.log',work+f+'.log');else write(receiptRel+f+'.log','')}
copy(receiptRel+'Replay.log',work+'Replay.log')
for(const f of ['arithfunc-squarefree-mu-plan.mjs','arithfunc-squarefree-mu-verify.mjs','prepare-arithfunc-squarefree-mu-host.mjs','arithfunc-squarefree-mu-package.mjs'])copy(base+'generator/'+f,'survey/fin-functions/'+f)
const r=json(out(receiptRel+'evidence.json')),task=json(out(receiptRel+'task.json'))
assert.ok(r.standalone)
for(const k of ['task','proof','replay'])assert.equal(r.sha256[k],hf(receiptRel+(k==='replay'?'Replay.lean':k+'.json')))
const bridge=receiptRel+'ArithMu.lean',cmp=read(out(bridge))
const existing=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)])
const entries=[]
for(const [name,short]of rows){
 const source='ArithmeticFunction.IsMultiplicative.'+name;assert.ok(!existing.has(source),'already credited '+source)
 const theorem='Peanlib.ArithMu.'+short,fresh=receiptRel+'Fresh_'+short+'.lean',log=receiptRel+'Fresh_'+short+'.log'
 copy(fresh,work+'Fresh_'+short+'.lean');copy(log,work+'Fresh_'+short+'.log')
 const report=read(out(log)),raw=JSON.parse(report.split('\n')[0]),ft=read(out(fresh)),ty=normalizedTypeForDeclaration(cmp,theorem);assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 const c={evidence_path:receiptRel+'evidence.json',task_path:receiptRel+'task.json',proof_path:receiptRel+'proof.json',replay_path:receiptRel+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'complete-PA-squarefree-divisor-expansion-and-Moebius-sign-multiplicativity-native-generic-CommRing-weighted-fold',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.map(n=>dep(receiptRel+n+'.lean')),paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(base+'README.md',`# Full generic Möbius-weighted squarefree one-sub identity\n\nComplete original ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree source, retaining arbitrary universe and supplied CommRing, full original multiplicative function and squarefree hypothesis. The actual single unconditional checked object-language PA conjunction joins the complete previously checked squarefree divisor/convolution expansion graph and the entire previously checked Möbius multiplicative/sign/prime graph. Both immutable previous formulas are extracted literally from the new official V3 stock derivation by PriorProjection and MuProjection, preserving the previous finite arithmetic source helpers and mechanically renaming the Möbius native namespace to avoid collisions. Neither original Mathlib source proof is used. The native proof constructs a weighted multiplicative function using the PA-checked Möbius values on 0/±1, their PA multiplicativity and prime value −1. The finite sign cast into any supplied CommRing is independently proved from its exact additive structure field and generic supplied ring laws, then the checked native whole squarefree divisor sum theorem gives the full actual weighted product. Zero-axiom native full source proof, independent actual stock replay and fresh original kernel definitional equality/typed-let, raw dependencies disclosed and opaque source proof exclusion.\n`)
console.log('PASS exact raw stock squarefree Moebius weighted product',entries.length,'sha',hf(base+'entries.json'))


