import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-digits-sum23/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96);
const table={scope_digits_sum:[
 ['Nat.modEq_digits_sum','exactSum','∀ b c : Nat, c%b=1 → ∀ n : Nat, n%b=sumNat (cleanDigits c n)%b',`  intro b c H n
  let l := cleanDigits c n
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro append pair1
  apply pair1
  intro law pair2
  apply pair2
  intro residue dvdLaw
  have mEq := residue c b (c%b) ((nmodIff _ _ _).mpr rfl)
  have eqOne := (nModEqIff b c (c%b)).mp mEq
  have modOne : c%b=1%b := eqOne.trans (congrArg (fun x=>x%b) H)
  let f := hornerScan c l 0
  let g := hornerScan 1 l 0
  apply withTwoTables append l.length f g
  intro a h d e tf tg
  have step := joint2Law (F := hStep c) (G := hStep 1) (δ := fun i=>readNat l.reverse i) tf tg (fun _ _ => rfl) (fun _ _ => rfl)
  have cert := law c 1 b a h d e l.length (f l.length) (g l.length) ((nModEqIff _ _ _).mpr modOne) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have congruence := (nModEqIff b _ _).mp cert
  have start : f l.length=n := (hornerScanEnd c l).trans (digitsInverseNative c n)
  have finish : g l.length=sumNat l := (hornerScanEnd 1 l).trans (hornerOneSum l)
  exact deny ((congrArg (fun x=>x%b) start).symm.trans (congruence.trans (congrArg (fun x=>x%b) finish)))`],
 ['Nat.modEq_three_digits_sum','exactSumThree','∀ n : Nat, n%3=sumNat (cleanDigits 10 n)%3',`  intro n; exact exactSum 3 10 rfl n`,'exactSum'],
 ['Nat.modEq_nine_digits_sum','exactSumNine','∀ n : Nat, n%9=sumNat (cleanDigits 10 n)%9',`  intro n; exact exactSum 9 10 rfl n`,'exactSum'],
 ['Nat.dvd_iff_dvd_digits_sum','exactDvd','∀ b c : Nat, c%b=1 → ∀ n : Nat, b∣n ↔ b∣sumNat (cleanDigits c n)',`  intro b c H n
  let t := sumNat (cleanDigits c n)
  have mod := (nModEqIff b n t).mpr (exactSum b c H n)
  constructor
  · intro H
    apply (nDvdIff b t).mp
    intro no
    apply Replay.exportedNegative
    intro app p1; apply p1
    intro law p2; apply p2
    intro residue dvdLaw
    exact dvdLaw b n t mod (fun fwd rev=>fwd ((nDvdIff b n).mpr H) no)
  · intro H
    apply (nDvdIff b n).mp
    intro no
    apply Replay.exportedNegative
    intro app p1; apply p1
    intro law p2; apply p2
    intro residue dvdLaw
    exact dvdLaw b n t mod (fun fwd rev=>rev ((nDvdIff b t).mpr H) no)`],
 ['Nat.three_dvd_iff','exactDvdThree','∀ n : Nat, 3∣n ↔ 3∣sumNat (cleanDigits 10 n)',`  intro n; exact exactDvd 3 10 rfl n`,'exactDvd'],
 ['Nat.nine_dvd_iff','exactDvdNine','∀ n : Nat, 9∣n ↔ 9∣sumNat (cleanDigits 10 n)',`  intro n; exact exactDvd 9 10 rfl n`,'exactDvd']
]}
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'DigitSumView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.Digits.Div\n'+inc+'\nnamespace Peanlib.DigitSumExact\nopen Peanlib.ScopeListSum Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.DigitSumExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.DigitSumExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.DigitSumExact.'+key,hook='Peanlib.DigitSumExact.'+(via??key),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.DigitSumExact.raw_'+key,checked='Peanlib.DigitSumExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
