
import {read,here,json,sha,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {mkdirSync,writeFileSync,existsSync,copyFileSync} from 'node:fs'
import {join,delimiter} from 'node:path'
import {proposition,comparisonLemmas,supportIds,auxiliaryProofs} from './canonical-power-bridge.mjs'
import {helpers} from './divisor-valuation-helpers.mjs'
const base=here('.work/nat-roots13'),out=join(base,'evidence')
mkdirSync(out,{recursive:true})
import {createReceiptIndex} from '../../tools/receipt-index.mjs'
const receiptIndex=createReceiptIndex()
const worker=prover([...json('pa.json'),...helpers]),plans=JSON.parse(read('.work/nat-roots13/plans-divisor.json'))
const groups=Map.groupBy(plans,x=>x.id),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1)
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH
const ns=mode=>'Peanlib.NatStructuralExact'+mode, exactName=(mode,i)=>ns(mode)+'.exact_'+i
const tick=String.fromCharCode(96)
const proofText=(r,i,mode)=>'theorem exact_'+i+' : '+(mode==='Normalized'?r.normalizedType:'type_of% @'+r.name)+' := by\n'+(r.binders.length?'  intro '+r.binders.join(' ')+'\n':'')+'  have certificate := Peanlib.Structural.original '+r.args.join(' ')+'\n  exact '+r.host+'\n'
const supportNames=['subGraph','minGraph','maxGraph','divGraph','modGraph','dvdGraph','gcdGraph','lcmGraph']
function exactSource(batch,mode){
 const src='import GraphBridge\n'+[...new Set(batch.map(([r])=>srcs.get(r.name)))].map(m=>'import '+m).join('\n')+'\nnamespace '+ns(mode)+'\nset_option maxHeartbeats 8000000\n'
 return src+batch.map(([r,i])=>proofText(r,i,mode)).join('\n')+'\nend '+ns(mode)+'\n'+batch.map(([,i])=>'#print axioms '+exactName(mode,i)).join('\n')+'\n'
}
function freshSource(batch,mode,strict){
 const mod='FinExact'+mode,rows=batch.map(([r,i])=>'('+tick+r.name+','+tick+exactName(mode,i)+','+tick+ns(mode)+'.checked_'+i+')').join(',')
 return 'import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let pairs : Array (Name × Name × Name) := #['+rows+']\n  for (source, proof, checked) in pairs do\n    try\n      let env ← getEnv\n      let some (.thmInfo raw) := env.find? source | throwError "source missing"\n      let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n      if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n      unless clean.value.getUsedConstants.contains '+tick+'Peanlib.Structural.original do throwError "PA export missing"\n      let proofDeps ← collectAxioms proof\n      unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"\n      let mut rawDeps : Array String := #[]\n      for c in raw.type.getUsedConstants do\n        for ax in ← collectAxioms c do\n          unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n      let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion"\n      let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n      let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"\n'+(mode==='Raw'?'      addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n      let checkedDeps ← collectAxioms checked\n      unless checkedDeps.isEmpty do throwError "raw source declaration has axioms"\n':'')+'      IO.println ((toJson (source.toString,rawDeps)).compress)\n    catch e =>\n'+(strict?'      throw e\n':'      IO.println ((toJson (source.toString,"FAILED")).compress)\n')+batch.map(([,i])=>'#print axioms '+(mode==='Raw'&&strict?ns(mode)+'.checked_'+i:exactName(mode,i))).join('\n')+'\n'
}
function auditSubset(batch,mode,dir,env,phase){
 if(!batch.length)return []
 const mod='FinExact'+mode,check='CheckFinExact'+mode
 let good=batch
 while(good.length){
  const text=exactSource(good,mode)
  writeFileSync(join(dir,mod+'.lean'),text)
  try{
   let t=performance.now();const log=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});phase.exactMs+=performance.now()-t
   const next=good.filter(([,i])=>log.includes("'"+exactName(mode,i)+"' does not depend on any axioms"))
   if(next.length===good.length)break
   good=next
  }catch(e){
   // Locate actual compiler error spans; if output is truncated, split into
   // individual shape probes instead of assuming acceptance.
   const failed=Array.from(e.message.matchAll(new RegExp(mod+'\\.lean:(\\d+):\\d+: error:', 'g')),m=>Number(m[1]))
   const head=text.split('theorem exact_')[0].split('\n').length
   let offset=head;const reject=new Set()
   for(const [r,i]of good){const len=proofText(r,i,mode).split('\n').length; if(failed.some(n=>n>=offset&&n<offset+len))reject.add(i);offset+=len}
   if(!reject.size){if(good.length===1)good=[];else{const survivors=[];for(const row of good){try{writeFileSync(join(dir,mod+'.lean'),exactSource([row],mode));const s=run('lean',[mod+'.lean'],{cwd:dir,env});if(s.includes("'"+exactName(mode,row[1])+"' does not depend on any axioms"))survivors.push(row)}catch{}}good=survivors;if(survivors.length===0)break}}
   else good=good.filter(([,i])=>!reject.has(i))
  }
 }
 if(!good.length)return []
 // Probe kernel conversion at all actual source types; retain only successful
 // rows, and then recompile/re-import the final strict module if needed.
 writeFileSync(join(dir,check+'.lean'),freshSource(good,mode,false))
 let t=performance.now(),probe=run('lean',[check+'.lean'],{cwd:dir,env});phase.freshMs+=performance.now()-t
 const parsed=new Map(probe.split('\n').filter(s=>s.startsWith('[')).map(s=>JSON.parse(s)))
 const checked=good.filter(([r])=>Array.isArray(parsed.get(r.name)))
 if(!checked.length)return []
 if(checked.length!==good.length){writeFileSync(join(dir,mod+'.lean'),exactSource(checked,mode));t=performance.now();run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});phase.exactMs+=performance.now()-t}
 writeFileSync(join(dir,check+'.lean'),freshSource(checked,mode,true));t=performance.now();const audit=run('lean',[check+'.lean'],{cwd:dir,env});phase.freshMs+=performance.now()-t
 const final=new Map(audit.split('\n').filter(s=>s.startsWith('[')).map(s=>JSON.parse(s)))
 for(const [r,i]of checked){const nm=mode==='Raw'?ns(mode)+'.checked_'+i:exactName(mode,i);if(!Array.isArray(final.get(r.name))||!audit.includes("'"+nm+"' does not depend on any axioms"))throw Error('incomplete fresh exact audit for '+r.name)}
 writeFileSync(join(dir,'ExactImport'+mode+'.log'),audit)
 return checked.map(([r,i])=>({r,i,mode,sourceTypeAxioms:final.get(r.name),mod,check}))
}
const log=[],timings=[]
for(const [j,[id,batch]]of [...groups].entries()){
 if(j%jobs!==idx)continue
 const dir=join(out,id),phase={id,sources:batch.length,verified:0,retained:false,paMs:0,replayInterpretationCompileMs:0,exactMs:0,freshMs:0};let t=performance.now()
 try{
  if(existsSync(join(dir,'GraphBridge.olean')))continue;
  if(!existsSync(dir)){
   const p=batch[0],hit=receiptIndex.lookup(p.task);
   if(hit?.preferredEvidencePath){
     const r=hit.receipts.find(x=>x.evidencePath===hit.preferredEvidencePath);mkdirSync(dir,{recursive:true});for(const [src,name]of [[r.taskPath,'task.json'],[r.proofPath,'proof.json'],[r.replayPath,'Replay.lean'],[r.evidencePath,'evidence.json']])copyFileSync(here(src),join(dir,name));phase.reusedReceipt=r.evidencePath;console.log('VALIDATED RECEIPT REUSE',p.name,r.evidencePath);
   }else{const res=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true});if(!res.ok){phase.paMs=performance.now()-t;console.log('PA MISS',id,JSON.stringify(res.trial));continue}saveResult(res,dir);phase.retained=installReplayArtifacts(res,dir)}

  }
  phase.paMs=performance.now()-t;t=performance.now()
  if(!phase.retained)run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
  const ast=batch[0].ast,needs=supportIds(ast),aux=auxiliaryProofs([{id:'new_scope_structural',needs}])
  const [statement,logical]=proposition(ast)
  const replay=read('.work/nat-roots13/evidence/'+id+'/Replay.lean')
  const currentPrelude=replay.slice(0,replay.indexOf('\nnamespace Replay\n'));const preludes=[currentPrelude,...aux.map(a=>a.prelude)].sort((a,b)=>b.length-a.length);const longest=preludes[0];for(const p of preludes)if(!longest.startsWith(p.trimEnd()))throw Error('incompatible graph support replay preludes');const extension=longest.slice(currentPrelude.length)
  const neg=replay.match(/^theorem exportedNegative :\n    (.+) :=$/m)?.[1]
  if(!neg)throw Error('missing independent negative export')
  const originalCode=batch[0].name==='Nat.exists_factorization_lt_of_lt'?`theorem original : ${proposition(batch[0].sourceAst)[0]} := by\n  intro a b ha hb\n  obtain ⟨p,_,hp⟩ := equivalent.mp Replay.exportedNegative a b ha hb\n  exact ⟨p,hp⟩\n`:`theorem original : ${statement} := equivalent.mp Replay.exportedNegative\n`;
  const graph='import Replay\n'+extension+'\n'+comparisonLemmas()+'\n'+aux.map(a=>a.cert).join('\n')+'\nnamespace Peanlib.Structural\nopen Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\ntheorem equivalent : '+neg+' ↔ '+statement+' :=\n  '+logical+'\n'+originalCode+'end Peanlib.Structural\n#print axioms Peanlib.Structural.equivalent\n#print axioms Peanlib.Structural.original\n'
  writeFileSync(join(dir,'GraphBridge.lean'),graph)
  writeFileSync(join(dir,'graph-support.json'),JSON.stringify(aux.map(a=>({id:a.id,task:a.task,replay:a.replay})),null,2)+'\n')
  const audit=run('lean',['--root=.','-o','GraphBridge.olean','GraphBridge.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}})
  if(audit.includes('depends on axioms:')||!audit.includes("'Peanlib.Structural.equivalent' does not depend on any axioms")||!audit.includes("'Peanlib.Structural.original' does not depend on any axioms"))throw Error(audit)
  phase.replayInterpretationCompileMs=performance.now()-t
  console.log('GRAPH VERIFIED',id,batch.map(x=>x.name).join(','))
 }catch(e){console.log('FAIL',id,e.message.slice(-1000))}finally{timings.push(phase);writeFileSync(join(base,'divisor-timing-'+idx+'.json'),JSON.stringify(timings,null,2)+'\n')}
}
await worker.close()




