// Build one importable module from independent, already pinned PA
// replays. Never paste a Mathlib proof or take Lean source as input.
import assert from 'node:assert/strict'
import {existsSync,mkdirSync,mkdtempSync,rmdirSync,unlinkSync,writeFileSync} from 'node:fs'
import {delimiter,join,resolve} from 'node:path'
import {read,here,peanis,pretty,pin,run,sha,json} from './environment.mjs'
import {checkerPin,leanPin,receipt,names,expectedLog,serialize,paths} from './records.mjs'
import {canonicalInventory,inventory} from './progress.mjs'
import {arithmeticFor,generalArithmetic} from './natural.mjs'
import {checkout,environment} from '../survey/workspace.mjs'
import {revision} from '../survey/catalog.mjs'
import {replayParts,comparisonLemmas,bridge,auxiliaryProofs,mathlibModule,importAudit} from '../survey/bridges.mjs'

const generalRewriting=[
  'Peanlib.Rewriting.appendContext',
  'Peanlib.Rewriting.under',
  'Peanlib.Rewriting.under_at',
  'Peanlib.Rewriting.Conversion.ofIff',
  'Peanlib.Rewriting.Conversion.refl',
  'Peanlib.Rewriting.Conversion.symm',
  'Peanlib.Rewriting.Conversion.trans',
  'Peanlib.Rewriting.Conversion.imp',
  'Peanlib.Rewriting.Conversion.neg',
  'Peanlib.Rewriting.Conversion.conj',
  'Peanlib.Rewriting.Conversion.iff',
  'Peanlib.Rewriting.Conversion.allN',
  'Peanlib.Rewriting.Conversion.exN',
  'Peanlib.Rewriting.Conversion.convert',
  'Peanlib.Rewriting.Conversion.certificate',
  'Peanlib.Rewriting.Conversion.check_convert',
  'Peanlib.Rewriting.Conversion.accept_convert',
  'Peanlib.Rewriting.Conversion.accepted_iff',
  'Peanlib.Rewriting.Conversion.check_iff',
  'Peanlib.Rewriting.Conversion.accept_iff_proof',
  'Peanlib.Rewriting.Context.fill',
  'Peanlib.Rewriting.Context.lift',
  'Peanlib.Rewriting.Context.back',
  'Peanlib.Rewriting.Context.accept_back',
  'Peanlib.Rewriting.Context.accepted_iff'
]
const general=['accepted_iff','certify','consistentPA','noAcceptedFalse'].map(n=>'Peanlib.'+n).concat(generalArithmetic,generalRewriting)
const imports=`import Peanis
import Peanis.Replay
import Peanis.Sharing
import Lean.Elab.Command
import Lean.Util.CollectAxioms
`
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
const release=join(peanis,'.lake','build','lib','lean')
const outputFiles=['Peanlib.lean','Check.lean','Peanlib.olean','lean-toolchain','module.json',
  'task.json','proof.json','evidence.json','Replay.lean','AsMathlib.lean','CheckImport.lean','AsMathlib.olean']

export function selectRows(selection,result,survey){
  assert.ok(Array.isArray(selection)&&selection.every(n=>typeof n==='string'&&n.length),'Use a list of lemma IDs')
  assert.ok(selection.length||result,'Choose one or more lemmas or supply a pinned draft')
  // Only named selections can resolve Mathlib comparison aliases.
  const data=selection.length?survey??canonicalInventory():undefined
  const compared=selection.length?data.compared:new Map()
  const available=new Set(names()),matches=new Map([...compared.values()].map(s=>[s.id,s]))
  const ids=selection.map(n=>compared.get(n)?.id??n)
  assert.equal(new Set(ids).size,ids.length,'Repeated lemma in module')
  for(const id of ids)assert.ok(available.has(id),'Unknown or unverified PA lemma '+id)
  const selected=ids.map(id=>{
    const evidence=receipt(id),hit=matches.get(id)
    if(!hit)return {id,evidence,...replayParts(id)}
    const prepared=bridge(data.all.get(hit.name),id)
    assert.equal(sha(prepared.code),hit.bridge)
    assert.equal(prepared.task,hit.task)
    assert.equal(prepared.replay,hit.replay)
    return {...prepared,evidence}
  })
  if(result){
    assert.ok(result.ok&&result.kernel&&result.summary.standalone&&result.summary.theory==='pa')
    assert.equal(result.evidence.receiptSchema,undefined,'Compound module assembler requires its historical replay layout; use standalone checked receipt instead')
    assert.ok(!available.has('submission'),'Reserved module name')
    assert.equal(sha(result.src),result.evidence.sha256.replay)
    selected.push({id:'submission',evidence:result.evidence,...replayParts('submission',result.src)})
  }
  return [...selected,...auxiliaryProofs(selected)].map(row=>{
    const task=row.id==='submission'?JSON.parse(result.taskText):json(paths(row.id).task)
    return {...row,arithmetic:arithmeticFor(task[1],'Peanlib.Checked.'+row.id)}
  })
}

// The released emitter appends analysis support before the independent
// block checker. A short estimate and a long arithmetic replay can need
// different suffixes. Keep each exact section once and reject conflicts.
export function mergePreludes(rows){
  assert.ok(rows.length)
  const blocks=new Set(),cores=new Set()
  for(const {prelude} of rows){
    const start=prelude.indexOf('/- Reduce memory during independent replay.')
    if(start<0){
      assert.ok(!prelude.includes('namespace Peanis.ReplayBlock'))
      cores.add(prelude.trimEnd())
      continue
    }
    const block=prelude.slice(start).trimEnd()
    assert.ok(block.endsWith('end Peanis.ReplayBlock'))
    blocks.add(block)
    cores.add(prelude.slice(0,start).trimEnd())
  }
  assert.ok(blocks.size<=1,'Incompatible block checkers')
  const longest=[...cores].sort((a,b)=>b.length-a.length)[0]
  for(const core of cores)assert.ok(longest.startsWith(core),'Incompatible replay preludes')
  return [longest,...blocks].join('\n\n')+'\n'
}

export function makeSources(rows,linked=false){
  const prelude=mergePreludes(rows)
  const components=rows.map(({id,name,statement,evidence,auxiliary,needs,arithmetic})=>{
    const prefix='Peanlib.Checked.'+id
    const declarations=evidence.zeroAxiomDeclarations.map(n=>n.replace(/^Replay\./,prefix+'.'))
    if(name)declarations.push(prefix+'.equivalent',prefix+'.original')
    if(arithmetic)declarations.push(...arithmetic.declarations)
    return {id,namespace:prefix,task:evidence.sha256.task,proof:evidence.sha256.proof,
      replay:evidence.sha256.replay,ordinaryExportPremise:evidence.ordinaryExportPremise,
      ...(auxiliary?{auxiliary:true}:{}),
      arithmetic:arithmetic?{statement:arithmetic.statement,bounded:arithmetic.bounded,premises:[]}:null,
      ...(name?{mathlibName:name,statement,originalPremises:[],needs}:{}),declarations}
  })
  const certificates=rows.map(r=>r.cert).join('\n')+'\n'+rows.map(r=>r.code??'').join('\n')
  const source=[linked?imports:prelude,read('tools/Guarantee.lean.inc'),
    read('tools/Rewriting.lean.inc'),
    read('tools/Arithmetic.lean.inc'),rows.some(r=>r.code)?comparisonLemmas():'',certificates,
    rows.map(r=>r.arithmetic?.code??'').join('\n')].join('\n')
  const declarations=[...general,...components.flatMap(c=>c.declarations)]
  const check=['import Peanlib','',
    'example : ¬ ∃ d, Peanis.accept .pa .bot d := Peanlib.noAcceptedFalse','',
    ...components.map(({namespace:n})=>
      'example : Peanlib.PAResult '+n+'.target := Peanlib.certify '+n+'.verified'),
    '',...declarations.map(n=>'#print axioms '+n),''].join('\n')
  assert.doesNotMatch(source,/\b(?:sorry|admit|native_decide|Classical\.choice)\b|^\s*axiom\s/m)
  assert.doesNotMatch(source,/^import Mathlib/m)
  return {source,check,components,declarations}
}

// A Mathlib view is optional and checked only after the independent
// module is built. It cannot change the PA proofs or their imports.
function viewSources(rows,mode,survey){
  assert.ok(['lake','lean-path'].includes(mode),'Invalid Mathlib environment')
  const matched=rows.filter(r=>r.name)
  assert.ok(matched.length,'Choose at least one verified Mathlib port for the view')
  const env=environment(checkout(),mode==='lean-path')
  const source=mathlibModule(matched,'Peanlib'),check=importAudit(matched,survey.typeAxioms)
  const exports=matched.map(({id,name})=>{
    const record=survey.compared.get(name)
    assert.equal(id,record.id)
    return {id,name,exact:record.exactName,normalized:record.normalized,
      mathlibTypeAxioms:survey.typeAxioms.get(name),axioms:[],premises:[]}
  })
  return {source,check,env,exports}
}
function checkedView(view,put,lean,dir,linked,inline){
  const {source,check,exports}=view
  const env={...view.env,LEAN_PATH:[dir,linked?release:null,view.env.LEAN_PATH].filter(Boolean).join(delimiter)}
  put('AsMathlib.lean',source)
  put('CheckImport.lean',check)
  const audit=lean(['--root=.','-o','AsMathlib.olean','AsMathlib.lean'],env)
  assert.equal(audit.trim(),'Kernel checked '+exports.length+' original Mathlib signatures with zero axioms.')
  const replay=lean(['CheckImport.lean'],env)
  assert.equal(replay.trim(),'Re-imported '+exports.length+' axiom-free theorems at the exact source types.')
  return {module:'AsMathlib',revision,kernel:true,importChecked:true,axioms:[],exports,
    sha256:{source:sha(source),check:sha(check)},...(inline?{source,check}:{})}
}

// The only additional path for a linked module is the pinned release.
// In either case a second Lean process must successfully import the
// generated .olean and audit the theorems by their public names.
export function compileModule(selection,{directory,linked=false,result,survey,mathlib,sourceCertificate}={}){
  if(sourceCertificate){
    assert.ok(result?.ok&&result.kernel&&result.summary.standalone&&sourceCertificate.newKernelCheck&&!sourceCertificate.exactHostIncluded,'Expected freshly checked source certificate')
    assert.equal(mathlib,undefined,'Source-certificate modules cannot silently claim archived Mathlib host aliases')
    assert.deepEqual(result.evidence.sha256,sourceCertificate.receipt.sha256,'Source module changed the recorded PA certificate')
  }
  leanPin()
  if(linked)checkerPin()
  assert.ok(Array.isArray(selection)&&selection.every(n=>typeof n==='string'&&n.length),'Use a list of lemma IDs')
  // Retain the full canonical audit for names and Mathlib views. The source-certificate
  // loader has already audited the exact receipt and freshly checked its proof.
  // A module with no names or Mathlib view does not consult the comparison map.
  // A hybrid source-certificate plus named selection retains its full inventory
  // audit; ordinary canonical-only module exports need only the canonical view.
  const data=selection.length||mathlib!==undefined?survey??(sourceCertificate?inventory():canonicalInventory()):undefined
  const rows=selectRows(selection,result,data)
  const view=mathlib===undefined?null:viewSources(rows,mathlib,data)
  const {source,check,components,declarations}=makeSources(rows,linked)
  let dir
  if(directory!==undefined){
    assert.ok(typeof directory==='string'&&directory.length,'Expected a new directory')
    dir=resolve(directory)
    mkdirSync(dir)
  }else{
    mkdirSync(here('.work'),{recursive:true})
    dir=mkdtempSync(here('.work','module-'))
  }
  const put=(name,text)=>writeFileSync(join(dir,name),text,{flag:'wx'})
  const env={...stock,LEAN_PATH:linked?release:''}
  const lean=(args,env)=>run('lean',args,{env,cwd:dir,timeout:21600000})
  try{
    put('lean-toolchain',read('lean-toolchain'))
    put('Peanlib.lean',source)
    put('Check.lean',check)
    const log=lean(['--root=.','-o','Peanlib.olean','Peanlib.lean'],env)
    assert.doesNotMatch(log,/depends on axioms:|error:|uses .*sorry/)
    const replay=lean(['Check.lean'],{...env,LEAN_PATH:[dir,env.LEAN_PATH].filter(Boolean).join(delimiter)})
    assert.equal(replay,expectedLog(declarations),'Import did not reproduce the complete axiom audit')
    const report={ok:true,kernel:true,inputTheory:'pa',theory:'pa',standalone:!linked,
      lean:'4.33.1',peanis:pin,module:'Peanlib',importChecked:true,axioms:[],
      sha256:{source:sha(source),check:sha(check)},general,components}
    if(sourceCertificate)report.sourceCertificate=sourceCertificate
    if(view)report.mathlib=checkedView(view,put,lean,dir,linked,directory===undefined)
    put('module.json',pretty(report))
    if(result){
      put('task.json',result.taskText)
      put('proof.json',result.proofText)
      put('evidence.json',serialize(result.evidence))
      put('Replay.lean',result.src)
    }
    return directory!==undefined?{...report,directory:dir}:{...report,source,check}
  }finally{
    if(directory===undefined){
      for(const name of outputFiles){
        const p=join(dir,name)
        if(existsSync(p))unlinkSync(p)
      }
      rmdirSync(dir)
    }
  }
}
