import {read,here,json,sha,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {mkdirSync,writeFileSync,copyFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const sourceFile=filename=>new URL(filename,import.meta.url),base=here('.work/fin-functions'),plans=json('.work/fin-functions/'+(process.argv[2]??'plans.json')),out=join(base,'evidence')
mkdirSync(out,{recursive:true})
const worker=prover(json('pa.json')),srcs=new Map()
for(const {path,decls} of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH,expected=n=>"'"+n+"' does not depend on any axioms\n",tick=String.fromCharCode(96)
const resultIndex=Number(process.argv[3]??0),resultPath=join(base,'results-'+resultIndex+'.json'),results=existsSync(resultPath)?JSON.parse(read('.work/fin-functions/results-'+resultIndex+'.json')):[]
for(const [id,batch] of Map.groupBy(plans,x=>x.id)){
 if(batch.every(r=>results.some(q=>q.source===r.name)))continue
 const dir=join(out,id)
 try{
  if(!existsSync(join(dir,'evidence.json'))){const p=batch[0],res=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true});if(!res.ok){console.log('PA MISS',id);continue}saveResult(res,dir);installReplayArtifacts(res,dir)}
  if(!existsSync(join(dir,'Replay.olean')))run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
  const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
  for(const [file,ns,names] of [['FinTableBase','Peanlib.FinTableBase.',['nLtIff','cellUnique','tableExists']],['FinTableSupport','Peanlib.FinTable.',['appendLaw','injectionLaw','missingLaw','surjectionLaw','tableEntry','mapCode','injCode','surjCode','missingCode','leOfInjective','ltOfInjectiveMissing','leOfSurjective','leOfEmbedding','nonemptyEmbeddingIff']],...(batch[0].findSupport?[['FinFindClean','Peanlib.FinFindClean.',['findX','find','findSpec','findMin']],['FinPredicateSupport','Peanlib.FinPredicate.',['append','compare','minimum','cellPredIff','leastCode','spec','leOfPos','min','eqIff','ltIff','leIff','ltFindIff','leFindIff','eqZero','pos','monoLe','mono','congrLe','congrAll']]]:[]),...(batch[0].optionSupport?[['FinOptionFind','Peanlib.FinOptionFind.',['foldl','goodStep','goodFinish','goGood','correct','find']],['FinDecision','Peanlib.FinDecision.',['existsLT','existsFin']],['FinOptionPredicate','Peanlib.FinOptionPredicate.',['existsOfIsSome','eqSomeOfExists','someOfIsSome','memIff','isSomeOfEqTrue','getOfEqTrue','isSomeDecide','decideSome','memDecide','getDecide','eqDite','decideDite']]]:[]),...(batch[0].suffixSupport?[['FinSuffixFind','Peanlib.FinSuffixFind.',['zero','tailExists','notZero','eqDite','offsetExists','offset']]]:[]),...(batch[0].countSupport?[['FinCountClean','Peanlib.FinCountClean.',['count','foldCount','countTally','countAppend','headLaw','stepsCode','shiftCode','tallyHead','succCountPrime','succCount']]]:[]),...(batch[0].downSupport?[['FinCountDownward','Peanlib.FinCountDownward.',['append','law','bitsCode','downCode','threshold']]]:[]),...(batch[0].sumSupport?[['FinSumClean','Peanlib.FinSumClean.',['tailSum','sumStep','foldSum','tailTally','sumAppend','deltaLaw','zeroLaw','relationCode','tallyRec','tailRec','tallyZero','tailLast']]]:[]),...(batch[0].greatestSupport?[['NatGreatest','Peanlib.NatGreatest.',['append','existsLaw','compare','cellIff','native','afterNative','realize','facts','eqIff','le','leGreatest','greatest','ofNeZero','eq','zero','ofNot','succ','eqZeroIff','pos','spec','monoRight','monoLeft','mono']]]:[]),...(batch[0].natFindSupport?[['NatFindClean','Peanlib.NatFindClean.',['wfLbp','findX','find','spec','min']],['NatFindPA','Peanlib.NatFindPA.',['cellIff','earliest','spec','leOfPos','min','eqIff','ltIff','leIff','leFindIff','ltFindIff','eqZero','pos','monoLe','mono','congrLe','congrAll','compSucc','addShift']]]:[]),...(batch[0].finNatSupport?[['FinNatFind','Peanlib.FinNatFind.',['bounded','boundedDec','boundedExists','valFind','natExists','finExists','natLt']]]:[]),...(batch[0].natCountSupport?[['NatCountPA','Peanlib.NatCountPA.',['goCount','rangeCount','countTally','append','zeroLaw','stepLaw','boundLaw','monoLaw','bitsCode','zero','succ','le','mono','one','succEq','succZero','ltSuccIff','succEqIff','succZeroIff','reflectLt','strictMono','inj']]]:[])]){
    copyFileSync(sourceFile(file+'.lean'),join(dir,file+'.lean'))
    const log=run('lean',['--root=.','-o',file+'.olean',file+'.lean'],{cwd:dir,env})
    if(log!==(file==='FinOptionFind'?expected('WellFounded.Nat.fix'):'')+names.map(n=>expected(ns+n)).join('')+(file==='FinFindClean'?'kernel Fin.find definitional identity\n':file==='FinOptionFind'?'kernel Fin.find? definitional identity\n':file==='FinDecision'?'kernel Fin existence decision definitional identity\n':file==='NatFindClean'?'kernel Nat.find definitional identity\n':''))throw Error(log)
  }
  for(const p of batch){
   if(results.some(q=>q.source===p.name))continue
   const key=sha(p.name).slice(0,12),ns='Peanlib.FinFunctionExact',thm=ns+'.exact_'+key
   let done=false
   for(const mode of (p.rawBoth?['Raw','Normalized']:p.rawFirst?['Raw']:p.findSupport?['Normalized']:['Raw','Normalized'])){
    if(mode==='Normalized'&&!p.normalizedType)continue
    const norm=mode==='Normalized',mod='FinFunctionExact'+mode+'_'+key,chk='Check'+mod,rep='ExactImport'+mode+'_'+key+'.log',checked=ns+'.checked_'+key
    const exact='import Replay\nimport FinTableSupport\n'+(p.findSupport?'import FinPredicateSupport\n':'')+(p.optionSupport?'import FinOptionPredicate\n':'')+(p.suffixSupport?'import FinSuffixFind\n':'')+(p.countSupport?'import FinCountClean\n':'')+(p.downSupport?'import FinCountDownward\n':'')+(p.sumSupport?'import FinSumClean\n':'')+(p.greatestSupport?'import NatGreatest\n':'')+(p.natFindSupport?'import NatFindPA\n':'')+(p.finNatSupport?'import FinNatFind\n':'')+(p.natCountSupport?'import NatCountPA\n':'')+'import '+srcs.get(p.name)+'\nnamespace '+ns+'\nset_option maxHeartbeats 10000000\nset_option linter.unusedVariables false\nset_option linter.deprecated false\ntheorem exact_'+key+' : '+(norm?p.normalizedType:'type_of% @'+p.name)+' := by\n'+(p.binders.length?'  intro '+p.binders.join(' ')+'\n':'')+'  have certificate := Replay.exportedNegative\n  exact '+p.host+'\nend '+ns+'\n#print axioms '+thm+'\n'
    try{
     writeFileSync(join(dir,mod+'.lean'),exact)
     let log=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env})
     if(log!==expected(thm))throw Error('nonempty axiom deps '+log)
     let fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env \u2190 getEnv\n  let source := '+tick+p.name+'\n  let proof := '+tick+thm+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n  let proofDeps \u2190 collectAxioms proof\n  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in \u2190 collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'
     fresh+=norm?'  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+thm+'\n':'  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let checkedDeps \u2190 collectAxioms '+tick+checked+'\n  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"\n#print axioms '+thm+'\n#print axioms '+checked+'\n'
     writeFileSync(join(dir,chk+'.lean'),fresh)
     const report=run('lean',[chk+'.lean'],{cwd:dir,env}),rawDeps=norm?JSON.parse(report.split('\n')[0]):[]
     if(norm&&!rawDeps.length)throw Error('normalized raw dependency array empty')
     if(report!==(norm?JSON.stringify(rawDeps)+'\n'+expected(thm):expected(thm)+expected(checked)))throw Error('bad fresh audit '+report)
     writeFileSync(join(dir,rep),report)
     results.push({source:p.name,id,theorem:thm,checked:norm?thm:checked,task:p.task,arithmeticStatement:p.ast,bridgePath:id+'/'+mod+'.lean',freshPath:id+'/'+chk+'.lean',reportPath:id+'/'+rep,normalized:norm,findSupport:!!p.findSupport,optionSupport:!!p.optionSupport,suffixSupport:!!p.suffixSupport,countSupport:!!p.countSupport,downSupport:!!p.downSupport,sumSupport:!!p.sumSupport,greatestSupport:!!p.greatestSupport,natFindSupport:!!p.natFindSupport,finNatSupport:!!p.finNatSupport,natCountSupport:!!p.natCountSupport,sourceTypeAxioms:rawDeps,normalizedType:norm?p.normalizedType:null,freshCheckKind:norm?'kernel_defeq_typed_let':'raw_source_declaration'})
     writeFileSync(resultPath,JSON.stringify(results,null,2)+'\n');console.log('VERIFIED',p.name,mode,rawDeps,'worker total',results.length);done=true;break
    }catch(e){console.log('EXACT MISS',p.name,mode,e.message.slice(-1400))}
   }
   if(!done)console.log('UNPORTED',p.name)
  }
 }catch(e){console.log('GROUP FAIL',id,e.message.slice(-5000))}
}
