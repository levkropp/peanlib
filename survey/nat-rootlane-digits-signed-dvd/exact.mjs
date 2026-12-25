import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-digits-signed-dvd25/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96);
const table={scope_signed_horner_dvd:[
 ['Nat.dvd_iff_dvd_ofDigits','exactDvd','∀ b c : Nat, ∀ d : Int, (b:Int)∣(c:Int)-d → ∀ n : Nat, b∣n ↔ (b:Int)∣signedHorner d (cleanDigits c n)',`  intro b c d H n
  let l := cleanDigits c n
  have C := signedBasesNew (c:Int) d b (differenceCongr b (c:Int) d H) l
  have E : signedHorner (c:Int) l=(n:Int) := (signedNatHorner c l).trans (congrArg Int.ofNat (digitsInverseNative c n))
  let A := encode (n:Int)
  let B := encode (signedHorner d l)
  have mod := (pairModBridge b A B (decode_encode _) (decode_encode _)).mpr (E ▸ C)
  constructor
  · intro hn
    have p := (pairDvdBridge b A (decode_encode _)).mpr ((naturalSignedDvd b n).mpr hn)
    apply (pairDvdBridge b B (decode_encode _)).mp
    intro no
    apply Replay.exportedNegative
    intro app pair
    apply pair
    intro law dvdLaw
    exact dvdLaw b A.pos A.neg B.pos B.neg mod (fun fwd rev=>fwd p no)
  · intro hn
    have p := (pairDvdBridge b B (decode_encode _)).mpr hn
    apply (naturalSignedDvd b n).mp
    apply (pairDvdBridge b A (decode_encode _)).mp
    intro no
    apply Replay.exportedNegative
    intro app pair
    apply pair
    intro law dvdLaw
    exact dvdLaw b A.pos A.neg B.pos B.neg mod (fun fwd rev=>rev p no)`],
 ['Nat.eleven_dvd_iff','exactElevenDvd','∀ n : Nat, 11∣n ↔ (11:Int)∣cleanAlt (cleanDigits 10 n)',`  intro n
  have H : (11:Int)∣(10:Int)-(-1:Int) := ⟨1,rfl⟩
  have C := exactDvd 11 10 (-1) H n
  rw [signedAltIdentity] at C
  exact C`,'exactDvd'],
 ['Nat.modEq_eleven_digits_sum','exactElevenMod','∀ n : Nat, Int.ModEq (11:Int) (n:Int) (cleanAlt (cleanDigits 10 n))',`  intro n
  let l := cleanDigits 10 n
  have H : Int.ModEq (11:Int) (10:Int) (-1:Int) := rfl
  have C := signedBasesNew 10 (-1) 11 H l
  have E : signedHorner (10:Int) l=(n:Int) := (signedNatHorner 10 l).trans (congrArg Int.ofNat (digitsInverseNative 10 n))
  rw [E,signedAltIdentity] at C
  exact C`,'signedBasesNew']
]}
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'SignedDvdView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.Digits.Div\n'+inc+'\nnamespace Peanlib.SignedDvdExact\nopen Peanlib.ScopeListSum Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedHorner\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.SignedDvdExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.SignedDvdExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.SignedDvdExact.'+key,hook=(via==='signedBasesNew'?'Peanlib.SignedHorner.signedBasesNew':'Peanlib.SignedDvdExact.'+(via??key)),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.SignedDvdExact.raw_'+key,checked='Peanlib.SignedDvdExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
