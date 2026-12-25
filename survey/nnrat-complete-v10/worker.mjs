import {read,here,json,sha,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {mkdirSync,writeFileSync,copyFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const sourceFile=filename=>new URL(filename,import.meta.url);const base=here('.work/nnrat-complete'),plans=json('.work/nnrat-complete/'+(process.argv[4]??'plans.json')),out=join(base,'evidence')
mkdirSync(out,{recursive:true})
const worker=prover(json('pa.json')),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1)
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH
const supportNames=['subGraph','minGraph','maxGraph','divGraph','modGraph','dvdGraph','gcdGraph','lcmGraph'],tick=String.fromCharCode(96)
const expected=n=>"'"+n+"' does not depend on any axioms\n"
const resultIndex=Number(process.argv[5]??idx),resultPath=join(base,'corrected-results-'+resultIndex+'.json'),results=existsSync(resultPath)?JSON.parse(read('.work/nnrat-complete/corrected-results-'+resultIndex+'.json')):[]
for(const [j,[id,batch]] of [...Map.groupBy(plans,x=>x.id).entries()].entries()){
 if(j%jobs!==idx||batch.every(r=>results.some(q=>q.source===r.name)))continue
 const dir=join(out,id)
 try{
  if(!existsSync(join(dir,'evidence.json'))){let p=batch[0],res=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true});if(!res.ok||(!p.negative&&!res.arithmeticSource)){console.log('PA MISS',id);continue}saveResult(res,dir);installReplayArtifacts(res,dir)}
  if(!existsSync(join(dir,'Replay.olean')))run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
  if(!batch[0].negative&&!existsSync(join(dir,'Arithmetic.olean')))run('lean',['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}})
  if(!existsSync(join(dir,'GraphSupport.olean'))){copyFileSync(sourceFile('GraphSupport.lean'),join(dir,'GraphSupport.lean'));let a=run('lean',['--root=.','-o','GraphSupport.olean','GraphSupport.lean'],{cwd:dir,env:stock});if(a!==supportNames.map(n=>expected('Peanlib.SubgraphSupport.'+n)).join(''))throw Error(a)}
  const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
  if(batch.some(p=>p.aboveSupport)&&!existsSync(join(dir,'AboveSupport.olean'))){copyFileSync(sourceFile('AboveSupport.lean'),join(dir,'AboveSupport.lean'));const log=run('lean',['--root=.','-o','AboveSupport.olean','AboveSupport.lean'],{cwd:dir,env});if(log!==expected('Peanlib.FinAboveSupport.aboveGraph'))throw Error(log)}
  if(batch.some(p=>p.predSupport)&&!existsSync(join(dir,'PredAboveSupport.olean'))){copyFileSync(sourceFile('PredAboveSupport.lean'),join(dir,'PredAboveSupport.lean'));const log=run('lean',['--root=.','-o','PredAboveSupport.olean','PredAboveSupport.lean'],{cwd:dir,env});if(log!==['aboveGraph','predClean','predCleanPositive','predAboveClean','predCleanGraph','predAboveGraph'].map(n=>expected('Peanlib.FinAboveSupport.'+n)).join('')+'predAbove variable function defeq\n')throw Error(log)}
  if(batch.some(p=>p.castSubSupport)&&!existsSync(join(dir,'CastSubSupport.olean'))){copyFileSync(sourceFile('CastSubSupport.lean'),join(dir,'CastSubSupport.lean'));const log=run('lean',['--root=.','-o','CastSubSupport.olean','CastSubSupport.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}});if(log!==expected('Peanlib.FinCastSubSupport.subModBound'))throw Error(log)}
  if(batch.some(p=>p.subCastBound)&&!existsSync(join(dir,'SubCastBound.olean'))){copyFileSync(sourceFile('SubCastBound.lean'),join(dir,'SubCastBound.lean'));const log=run('lean',['--root=.','-o','SubCastBound.olean','SubCastBound.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}});if(log!==expected('Peanlib.FinSubCastBound.bound'))throw Error(log)}
  if(batch.some(p=>p.auxSupport)&&!existsSync(join(dir,'PNatAuxSupport.olean'))){copyFileSync(sourceFile('PNatAuxSupport.lean'),join(dir,'PNatAuxSupport.lean'));const log=run('lean',['--root=.','-o','PNatAuxSupport.olean','PNatAuxSupport.lean'],{cwd:dir,env});if(log!==['auxGraph','predGraph'].map(n=>expected('Peanlib.PNatAuxSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.primeSupport)&&!existsSync(join(dir,'PNatPrimeSupport.olean'))){copyFileSync(sourceFile('PNatPrimeSupport.lean'),join(dir,'PNatPrimeSupport.lean'));const log=run('lean',['--root=.','-o','PNatPrimeSupport.olean','PNatPrimeSupport.lean'],{cwd:dir,env});if(log!==['MathlibView.natMonoid','MathlibView.primeIff','pmul','pdvd','fromNDvd','boundedPrimeRealize'].map(n=>expected('Peanlib.PNatCompletePrime.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratCoreSupport)&&!existsSync(join(dir,'NNRatCoreSupport.olean'))){copyFileSync(sourceFile('NNRatCoreSupport.lean'),join(dir,'NNRatCoreSupport.lean'));const log=run('lean',['--root=.','-o','NNRatCoreSupport.olean','NNRatCoreSupport.lean'],{cwd:dir,env});if(log!==['rint','rnat','NNQ','nnnum','nnden','ratFields','nnFields','nnNumInt','nnNat','nnzero','nnone','reducedRealize'].map(n=>expected('Peanlib.RatCoreBridge.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratOrderSupport)&&!existsSync(join(dir,'NNRatOrderSupport.olean'))){copyFileSync(sourceFile('NNRatIntegerSupport.lean'),join(dir,'NNRatIntegerSupport.lean'));let log=run('lean',['--root=.','-o','NNRatIntegerSupport.olean','NNRatIntegerSupport.lean'],{cwd:dir,env:stock});if(log!==['pos','neg','add','le','scale'].map(n=>expected('Peanis.Analysis.Difference.'+n)).join(''))throw Error(log);copyFileSync(sourceFile('NNRatOrderSupport.lean'),join(dir,'NNRatOrderSupport.lean'));log=run('lean',['--root=.','-o','NNRatOrderSupport.olean','NNRatOrderSupport.lean'],{cwd:dir,env});if(log!==['signedLe','signedLt','ratLeCross','ratLtCross','nnLeRaw','nnLtRaw','nnPosRaw','nnNonposRaw'].map(n=>expected('Peanlib.RatOrderBridge.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratInvSupport)&&!existsSync(join(dir,'NNRatInverseSupport.olean'))){copyFileSync(sourceFile('NNRatInverseSupport.lean'),join(dir,'NNRatInverseSupport.lean'));const log=run('lean',['--root=.','-o','NNRatInverseSupport.olean','NNRatInverseSupport.lean'],{cwd:dir,env});if(log!==['nonnegNatNum','rinvNN','nninv','nnInvGraph'].map(n=>expected('Peanlib.NNRatInverseSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratLiftSupport)&&!existsSync(join(dir,'NNRatLiftSupport.olean'))){copyFileSync(sourceFile('NNRatLiftSupport.lean'),join(dir,'NNRatLiftSupport.lean'));const log=run('lean',['--root=.','-o','NNRatLiftSupport.olean','NNRatLiftSupport.lean'],{cwd:dir,env});if(log!==['rmax','maxNonneg','nnTo'].map(n=>expected('Peanlib.NNRatLiftSupport.'+n)).join(''))throw Error(log)}
  for(const [flag,file,names] of [['ratNormSupport','NNRatNormalizeSupport',['Peanlib.RatNormalizeBridge.normNat','Peanlib.RatNormalizeBridge.nnDivNat']],['ratNormSupport','NNRatSignedNormalizeSupport',['Peanlib.RatSignedNormalizeBridge.normSigned','Peanlib.RatSignedNormalizeBridge.divSigned']],['ratProductSupport','NNRatProductSupport',['Peanlib.RatProductBridge.rmul','Peanlib.RatProductBridge.nnmul']],['ratAddSupport','NNRatAdditionSupport',['Peanlib.RatAdditionBridge.radd','Peanlib.RatAdditionBridge.nnadd']],['ratDivisionSupport','NNRatDivisionSupport',['Peanlib.RatDivisionBridge.rdiv','Peanlib.RatDivisionBridge.rdivFormula','Peanlib.NNRatDivisionSupport.nndiv']]]){
    if(!batch.some(p=>p[flag])||existsSync(join(dir,file+'.olean')))continue
    copyFileSync(sourceFile(file+'.lean'),join(dir,file+'.lean'))
    const log=run('lean',['--root=.','-o',file+'.olean',file+'.lean'],{cwd:dir,env})
    if(log!==names.map(expected).join(''))throw Error(log)
  }
  if(batch.some(p=>p.ratDivisionExtra)&&!existsSync(join(dir,'NNRatDivisionExtras.olean'))){copyFileSync(sourceFile('NNRatDivisionExtras.lean'),join(dir,'NNRatDivisionExtras.lean'));const log=run('lean',['--root=.','-o','NNRatDivisionExtras.olean','NNRatDivisionExtras.lean'],{cwd:dir,env});if(log!==['normSignedNat','normNatReduced'].map(n=>expected('Peanlib.NNRatDivisionExtras.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSubSupport)&&!existsSync(join(dir,'NNRatSubSupport.olean'))){copyFileSync(sourceFile('NNRatSubSupport.lean'),join(dir,'NNRatSubSupport.lean'));const log=run('lean',['--root=.','-o','NNRatSubSupport.olean','NNRatSubSupport.lean'],{cwd:dir,env});if(log!==['subCrossNat','liftRealize'].map(n=>expected('Peanlib.NNRatSubSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratCeilSupport)&&!existsSync(join(dir,'NNRatCeilSupport.olean'))){copyFileSync(sourceFile('NNRatCeilSupport.lean'),join(dir,'NNRatCeilSupport.lean'));const log=run('lean',['--root=.','-o','NNRatCeilSupport.olean','NNRatCeilSupport.lean'],{cwd:dir,env});if(log!==['rceil','nceil','ceilRealize'].map(n=>expected('Peanlib.NNRatCeilSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSignedAbs)&&!existsSync(join(dir,'NNRatSignedAbsSupport.olean'))){copyFileSync(sourceFile('NNRatSignedAbsSupport.lean'),join(dir,'NNRatSignedAbsSupport.lean'));const log=run('lean',['--root=.','-o','NNRatSignedAbsSupport.olean','NNRatSignedAbsSupport.lean'],{cwd:dir,env});if(log!==['rabs','iabs','intAbsRealize','absFields'].map(n=>expected('Peanlib.NNRatSignedAbsSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSignedCross)&&!existsSync(join(dir,'NNRatSignedCrossSupport.olean'))){copyFileSync(sourceFile('NNRatSignedCrossSupport.lean'),join(dir,'NNRatSignedCrossSupport.lean'));const log=run('lean',['--root=.','-o','NNRatSignedCrossSupport.olean','NNRatSignedCrossSupport.lean'],{cwd:dir,env});if(log!==['normCrossLe','intPosNat','normCrossLt'].map(n=>expected('Peanlib.NNRatSignedCrossSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratToNNCut)&&!existsSync(join(dir,'RatToNNCutSupport.olean'))){copyFileSync(sourceFile('RatToNNCutSupport.lean'),join(dir,'RatToNNCutSupport.lean'));const log=run('lean',['--root=.','-o','RatToNNCutSupport.olean','RatToNNCutSupport.lean'],{cwd:dir,env});if(log!==['cutLe','cutLt','toLe','leToPos','ltTo','toLtToPos','toLtTo','toLtToNonneg'].map(n=>expected('Peanlib.RatToNNCutSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratToNNMul)&&!existsSync(join(dir,'RatToNNMulSupport.olean'))){copyFileSync(sourceFile('RatToNNMulSupport.lean'),join(dir,'RatToNNMulSupport.lean'));const log=run('lean',['--root=.','-o','RatToNNMulSupport.olean','RatToNNMulSupport.lean'],{cwd:dir,env});if(log!==['rawMulNonpos','prodNonpos','toZero','mulZero','liftMul'].map(n=>expected('Peanlib.RatToNNMulSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratIntQuot)&&!existsSync(join(dir,'RatIntQuotSupport.olean'))){
    for(const file of ['RatSignedEncoding','RatIntSemantic','RatIntCongrBridge','RatIntDivGraph','RatIntQuotSupport']){
      copyFileSync(sourceFile(file+'.lean'),join(dir,file+'.lean'))
      const log=run('lean',['--root=.','-o',file+'.olean',file+'.lean'],{cwd:dir,env})
      if(log.split('\n').filter(Boolean).some(l=>!l.endsWith('does not depend on any axioms')))throw Error(log)
    }
  }
  if(batch.some(p=>p.ratSignedFraction)&&!existsSync(join(dir,'RatSignedFractionSupport.olean'))){copyFileSync(sourceFile('RatSignedFractionSupport.lean'),join(dir,'RatSignedFractionSupport.lean'));const log=run('lean',['--root=.','-o','RatSignedFractionSupport.olean','RatSignedFractionSupport.lean'],{cwd:dir,env});if(log!==['ratEqCross','divEqCross','mulRaw','divRaw','cancelMul','cancelDivLeft','cancelDivRight'].map(n=>expected('Peanlib.RatSignedFractionSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratFractionAdd)&&!existsSync(join(dir,'RatSignedFractionAddSupport.olean'))){copyFileSync(sourceFile('RatSignedFractionAddSupport.lean'),join(dir,'RatSignedFractionAddSupport.lean'));const log=run('lean',['--root=.','-o','RatSignedFractionAddSupport.olean','RatSignedFractionAddSupport.lean'],{cwd:dir,env});if(log!==['intAddMul','addRawSame'].map(n=>expected('Peanlib.RatSignedFractionAddSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratAddLe)&&!existsSync(join(dir,'RatToNNAddLeSupport.olean'))){copyFileSync(sourceFile('RatToNNAddLeSupport.lean'),join(dir,'RatToNNAddLeSupport.lean'));const log=run('lean',['--root=.','-o','RatToNNAddLeSupport.olean','RatToNNAddLeSupport.lean'],{cwd:dir,env});if(log!==['rawNumDecode','rawScaledDecode','addMono','leMax','addToLe'].map(n=>expected('Peanlib.RatToNNAddLeSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSquareSupport)&&!existsSync(join(dir,'RatSquareSupport.olean'))){copyFileSync(sourceFile('RatSquareSupport.lean'),join(dir,'RatSquareSupport.lean'));const log=run('lean',['--root=.','-o','RatSquareSupport.olean','RatSquareSupport.lean'],{cwd:dir,env});if(log!==['productFields','squareIff','squareIntCast','squareNatCast'].map(n=>expected('Peanlib.RatSquareSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratPowerSupport)&&!existsSync(join(dir,'RatPowerSupport.olean'))){
    for(const [file,names] of [['RatPowerGraph',['Peanlib.RatPowerCompare.nPowerIff','Peanlib.RatPowerCompare.nCoprimeIff']],['RatPowerSupport',['graphTotal','coprimePow','absPow','denPowPos','rpow','powNorm','nnPow','rzpow','nnzpow','coeZPow'].map(n=>'Peanlib.RatPowerSupport.'+n)]]){
      copyFileSync(sourceFile(file+'.lean'),join(dir,file+'.lean'))
      const log=run('lean',['--root=.','-o',file+'.olean',file+'.lean'],{cwd:dir,env})
      if(log!==names.map(expected).join(''))throw Error(log)
    }
  }
  if(batch.some(p=>p.ratPowerCross)&&!existsSync(join(dir,'RatPowerCrossSupport.olean'))){copyFileSync(sourceFile('RatPowerCrossSupport.lean'),join(dir,'RatPowerCrossSupport.lean'));const log=run('lean',['--root=.','-o','RatPowerCrossSupport.olean','RatPowerCrossSupport.lean'],{cwd:dir,env});if(log!==['powSide','crossCert','natPowMul','intPowMul','fractionPow'].map(n=>expected('Peanlib.RatPowerCrossSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSciSupport)&&!existsSync(join(dir,'RatScientificSupport.olean'))){copyFileSync(sourceFile('RatScientificSupport.lean'),join(dir,'RatScientificSupport.lean'));const log=run('lean',['--root=.','-o','RatScientificSupport.olean','RatScientificSupport.lean'],{cwd:dir,env});if(log!==['sciTotal','denPos10','rsci','sciNonneg','sciEq'].map(n=>expected('Peanlib.RatScientificSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratToNNInv)&&!existsSync(join(dir,'RatToNNInvSupport.olean'))){copyFileSync(sourceFile('RatToNNInvSupport.lean'),join(dir,'RatToNNInvSupport.lean'));const log=run('lean',['--root=.','-o','RatToNNInvSupport.olean','RatToNNInvSupport.lean'],{cwd:dir,env});if(log!==['invNonpos','liftInv','rmulComm','nnmulComm','liftDiv',"liftDiv'"].map(n=>expected('Peanlib.RatToNNInvSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratFloorSupport)&&!existsSync(join(dir,'RatFloorSupport.olean'))){copyFileSync(sourceFile('RatFloorSupport.lean'),join(dir,'RatFloorSupport.lean'));const log=run('lean',['--root=.','-o','RatFloorSupport.olean','RatFloorSupport.lean'],{cwd:dir,env});if(log!==['floorDef','ceilDef','edivScale','floorScaled','floorDiv','ceilDiv','floorUpper'].map(n=>expected('Peanlib.RatFloorSupport.'+n)).join(''))throw Error(log)}
  if(batch.some(p=>p.ratSqrtSupport)&&!existsSync(join(dir,'RatSqrtSupport.olean'))){
    for(const [file,names] of [['RatSqrtGraph',['Peanlib.RatSqrtCompare.rootCorrect','Peanlib.RatSqrtCompare.rootOnly']],['RatSqrtSupport',['natSqrtSquare','intSqrtSquare','rsqrt','sqrtSquare','absSq','existsSquare','sqrtNonneg','sqrtIntCast'].map(n=>'Peanlib.RatSqrtSupport.'+n)]]){
      copyFileSync(sourceFile(file+'.lean'),join(dir,file+'.lean'))
      const log=run('lean',['--root=.','-o',file+'.olean',file+'.lean'],{cwd:dir,env})
      if(log!==names.map(expected).join(''))throw Error(log)
    }
  }
  if(batch.some(p=>p.ratFractSupport)&&!existsSync(join(dir,'RatFractSupport.olean'))){copyFileSync(sourceFile('RatFractSupport.lean'),join(dir,'RatFractSupport.lean'));const log=run('lean',['--root=.','-o','RatFractSupport.olean','RatFractSupport.lean'],{cwd:dir,env});if(log!==['rfract','fractDen','fractNum','fractNumLtDen','fractInvNumLt'].map(n=>expected('Peanlib.RatFractSupport.'+n)).join(''))throw Error(log)}
  for(const p of batch){
   if(results.some(q=>q.source===p.name))continue
   const key=sha(p.name).slice(0,12),ns='Peanlib.NNRatStructural',thm=ns+'.exact_'+key
   let done=false
   for(const mode of ['Raw','Normalized']){
    if(mode==='Normalized'&&!p.normalizedType)continue
    const norm=mode==='Normalized',mod='NNRatExact'+mode+'_'+key,chk='Check'+mod,rep='ExactImport'+mode+'_'+key+'.log',checked=ns+'.checked_'+key
    const exact='import GraphSupport\n'+(p.negative?'import Replay\n':'import Arithmetic\n')+(p.predSupport?'import PredAboveSupport\n':p.aboveSupport?'import AboveSupport\n':'')+(p.castSubSupport?'import CastSubSupport\n':'')+(p.subCastBound?'import SubCastBound\n':'')+(p.auxSupport?'import PNatAuxSupport\n':'')+(p.primeSupport?'import PNatPrimeSupport\n':'')+(p.ratCoreSupport?'import NNRatCoreSupport\n':'')+(p.ratOrderSupport?'import NNRatOrderSupport\n':'')+(p.ratInvSupport?'import NNRatInverseSupport\n':'')+(p.ratLiftSupport?'import NNRatLiftSupport\n':'')+(p.ratNormSupport?'import NNRatSignedNormalizeSupport\n':'')+(p.ratProductSupport?'import NNRatProductSupport\n':'')+(p.ratAddSupport?'import NNRatAdditionSupport\n':'')+(p.ratDivisionSupport?'import NNRatDivisionSupport\n':'')+(p.ratDivisionExtra?'import NNRatDivisionExtras\n':'')+(p.ratSubSupport?'import NNRatSubSupport\n':'')+(p.ratCeilSupport?'import NNRatCeilSupport\n':'')+(p.ratSignedAbs?'import NNRatSignedAbsSupport\n':'')+(p.ratSignedCross?'import NNRatSignedCrossSupport\n':'')+(p.ratToNNCut?'import RatToNNCutSupport\n':'')+(p.ratToNNMul?'import RatToNNMulSupport\n':'')+(p.ratIntQuot?'import RatIntQuotSupport\n':'')+(p.ratSignedFraction?'import RatSignedFractionSupport\n':'')+(p.ratFractionAdd?'import RatSignedFractionAddSupport\n':'')+(p.ratAddLe?'import RatToNNAddLeSupport\n':'')+(p.ratSquareSupport?'import RatSquareSupport\n':'')+(p.ratPowerSupport?'import RatPowerSupport\n':'')+(p.ratPowerCross?'import RatPowerCrossSupport\n':'')+(p.ratSciSupport?'import RatScientificSupport\n':'')+(p.ratToNNInv?'import RatToNNInvSupport\n':'')+(p.ratFloorSupport?'import RatFloorSupport\n':'')+(p.ratSqrtSupport?'import RatSqrtSupport\n':'')+(p.ratFractSupport?'import RatFractSupport\n':'')+'import '+srcs.get(p.name)+'\nnamespace '+ns+'\nset_option maxHeartbeats 8000000\nset_option linter.unusedVariables false\nset_option linter.deprecated false\nset_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\ntheorem exact_'+key+' : '+(norm?p.normalizedType:'type_of% @'+p.name)+' := by\n'+(p.binders.length?'  intro '+p.binders.join(' ')+'\n':'')+'  have certificate := '+(p.negative?'Replay.exportedNegative':'Replay.arithmetic')+' '+p.args.join(' ')+'\n  exact '+p.host+'\nend '+ns+'\n#print axioms '+thm+'\n'
    try{
     writeFileSync(join(dir,mod+'.lean'),exact)
     let log=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env})
     if(log!==expected(thm))throw Error('nonempty axiom deps '+log)
     let fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+p.name+'\n  let proof := '+tick+thm+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains '+tick+(p.negative?'Replay.exportedNegative':'Replay.arithmetic')+' do throwError "PA export missing"\n  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'
     fresh+=norm?'  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+thm+'\n':'  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let checkedDeps ← collectAxioms '+tick+checked+'\n  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"\n#print axioms '+thm+'\n#print axioms '+checked+'\n'
     writeFileSync(join(dir,chk+'.lean'),fresh)
     const report=run('lean',[chk+'.lean'],{cwd:dir,env}),rawDeps=norm?JSON.parse(report.split('\n')[0]):[]
     if(norm&&!rawDeps.length)throw Error('normalized raw dependency array empty')
     if(report!==(norm?JSON.stringify(rawDeps)+'\n'+expected(thm):expected(thm)+expected(checked)))throw Error('bad fresh audit '+report)
     writeFileSync(join(dir,rep),report)
     results.push({source:p.name,id,aboveSupport:!!p.aboveSupport,predSupport:!!p.predSupport,castSubSupport:!!p.castSubSupport,subCastBound:!!p.subCastBound,auxSupport:!!p.auxSupport,primeSupport:!!p.primeSupport,ratCoreSupport:!!p.ratCoreSupport,ratOrderSupport:!!p.ratOrderSupport,ratInvSupport:!!p.ratInvSupport,ratLiftSupport:!!p.ratLiftSupport,ratNormSupport:!!p.ratNormSupport,ratProductSupport:!!p.ratProductSupport,ratAddSupport:!!p.ratAddSupport,ratDivisionSupport:!!p.ratDivisionSupport,ratDivisionExtra:!!p.ratDivisionExtra,ratSubSupport:!!p.ratSubSupport,ratCeilSupport:!!p.ratCeilSupport,ratSignedAbs:!!p.ratSignedAbs,ratSignedCross:!!p.ratSignedCross,ratToNNCut:!!p.ratToNNCut,ratToNNMul:!!p.ratToNNMul,ratIntQuot:!!p.ratIntQuot,ratSignedFraction:!!p.ratSignedFraction,ratFractionAdd:!!p.ratFractionAdd,ratAddLe:!!p.ratAddLe,ratSquareSupport:!!p.ratSquareSupport,ratPowerSupport:!!p.ratPowerSupport,ratPowerCross:!!p.ratPowerCross,ratSciSupport:!!p.ratSciSupport,ratToNNInv:!!p.ratToNNInv,ratFloorSupport:!!p.ratFloorSupport,ratSqrtSupport:!!p.ratSqrtSupport,ratFractSupport:!!p.ratFractSupport,negative:!!p.negative,theorem:thm,checked:norm?thm:checked,task:p.task,arithmeticStatement:p.ast,bridgePath:id+'/'+mod+'.lean',freshPath:id+'/'+chk+'.lean',reportPath:id+'/'+rep,normalized:norm,sourceTypeAxioms:rawDeps,normalizedType:norm?p.normalizedType:null,freshCheckKind:norm?'kernel_defeq_typed_let':'raw_source_declaration'})
     writeFileSync(resultPath,JSON.stringify(results,null,2)+'\n');console.log('VERIFIED',p.name,mode,rawDeps, 'worker total',results.length);done=true;break
    }catch(e){console.log('EXACT MISS',p.name,mode,e.message.slice(-800))}
   }
   if(!done)console.log('UNPORTED',p.name)
  }
 }catch(e){console.log('GROUP FAIL',id,e.message.slice(-1200))}
}
await worker.close()















