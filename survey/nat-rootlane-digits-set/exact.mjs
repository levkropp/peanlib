import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-digits-set26/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96);
const mapsOf='∀ {L : List Nat}, DigitRange b l L → NumberRange b l (hornerNat b L)'
const mapsDigits='∀ {n : Nat}, NumberRange b l n → DigitRange b l (paddedDigits b l n)'
const injOf='∀ {x : List Nat}, DigitRange b l x → ∀ {y : List Nat}, DigitRange b l y → hornerNat b x=hornerNat b y → x=y'
const injDigits='∀ {x : Nat}, NumberRange b l x → ∀ {y : Nat}, NumberRange b l y → paddedDigits b l x=paddedDigits b l y → x=y'
const leftInv='∀ {L : List Nat}, DigitRange b l L → paddedDigits b l (hornerNat b L)=L'
const rightInv='∀ {n : Nat}, NumberRange b l n → hornerNat b (paddedDigits b l n)=n'
const surjOf='∀ {n : Nat}, NumberRange b l n → ∃ L : List Nat, DigitRange b l L ∧ hornerNat b L=n'
const surjDigits='∀ {L : List Nat}, DigitRange b l L → ∃ n : Nat, NumberRange b l n ∧ paddedDigits b l n=L'
const pre='∀ {b : Nat}, 1<b → ∀ l : Nat, '
const table={scope_digits_set:[
 ['Nat.mapsTo_ofDigits','exactMapsOf',pre+mapsOf,`  intro b hb l L H
  exact H.1 ▸ combinedBound hb H.2`,'combinedBound'],
 ['Nat.lt_of_mem_digitsAppend','exactAppendBound','∀ {n b : Nat}, 1<b → ∀ l i : Nat, i∈paddedDigits b l n → i<b',`  intro n b hb l i H
  cases memAppendCases i (cleanDigits b n) (List.replicate (l-(cleanDigits b n).length) 0) H with
  | inl hd => exact combinedDigitBound hb hd
  | inr hz => exact (zeroMember i _ hz).symm ▸ Nat.lt_trans (Nat.zero_lt_succ _) hb`,'combinedDigitBound'],
 ['Nat.mapsTo_digitsAppend','exactMapsDigits',pre+mapsDigits,`  intro b hb l n H
  have Q := combinedLengthLe hb n H
  refine ⟨?_,fun x hx=>paddedBound hb l x hx⟩
  unfold paddedDigits
  exact (appendLengthClean _ _).trans ((congrArg (Nat.add _) (replicateLengthClean _ _)).trans (Peanlib.Compare.addSub Q))`,'combinedLengthLe'],
 ['Nat.injOn_ofDigits','exactInjOf',pre+injOf,`  intro b hb l x hx y hy H
  exact combinedInject hb (hx.1.trans hy.1.symm) hx.2 hy.2 H`,'combinedInject'],
 ['Nat.setInvOn_digitsAppend_ofDigits','exactInv',pre+'('+leftInv+') ∧ ('+rightInv+')',`  intro b hb l
  constructor
  · intro L HL
    have T := exactMapsDigits hb l (exactMapsOf hb l HL)
    apply combinedInject hb (T.1.trans HL.1.symm) T.2 HL.2
    exact (combinedAppendZero (cleanDigits b (hornerNat b L))).trans (combinedInverse b (hornerNat b L))
  · intro n H
    exact (combinedAppendZero (cleanDigits b n)).trans (combinedInverse b n)`,'combinedInverse'],
 ['Nat.bijOn_ofDigits','exactBijOf',pre+'('+mapsOf+') ∧ ('+injOf+') ∧ ('+surjOf+')',`  intro b hb l
  refine ⟨exactMapsOf hb l,exactInjOf hb l,?_⟩
  intro n h
  exact ⟨paddedDigits b l n,exactMapsDigits hb l h,(combinedAppendZero (cleanDigits b n)).trans (combinedInverse b n)⟩`,'combinedInverse'],
 ['Nat.bijOn_digitsAppend','exactBijDigits',pre+'('+mapsDigits+') ∧ ('+injDigits+') ∧ ('+surjDigits+')',`  intro b hb l
  refine ⟨exactMapsDigits hb l,?_,?_⟩
  · intro x hx y hy H
    have X : hornerNat b (paddedDigits b l x)=x := (combinedAppendZero (cleanDigits b x)).trans (combinedInverse b x)
    have Y : hornerNat b (paddedDigits b l y)=y := (combinedAppendZero (cleanDigits b y)).trans (combinedInverse b y)
    exact X.symm.trans ((congrArg (hornerNat b) H).trans Y)
  · intro L HL
    exact ⟨hornerNat b L,exactMapsOf hb l HL,(exactInv hb l).1 HL⟩`,'combinedInverse'],
 ['Nat.sum_digits_ofDigits_eq_sum','exactSum','∀ {b : Nat}, 1<b → ∀ {l : Nat} {L : List Nat}, DigitRange b l L → sumNat (cleanDigits b (hornerNat b L))=sumNat L',`  intro b hb l L HL
  have T := exactMapsDigits hb l (exactMapsOf hb l HL)
  have E : paddedDigits b l (hornerNat b L)=L := by
    apply combinedInject hb (T.1.trans HL.1.symm) T.2 HL.2
    exact (combinedAppendZero (cleanDigits b (hornerNat b L))).trans (combinedInverse b (hornerNat b L))
  exact (sumZeroPad (cleanDigits b (hornerNat b L)) (l-(cleanDigits b (hornerNat b L)).length)).symm.trans (congrArg sumNat E)`,'combinedInject']
]}
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'DigitSetView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.Digits.Lemmas\n'+inc+'\nnamespace Peanlib.DigitSetExact\nopen Peanlib.ScopeListSum Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.DigitSetExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.DigitSetExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.DigitSetExact.'+key,hook=(via?.startsWith('combined')?'Peanlib.ScopeListSum.'+via:'Peanlib.DigitSetExact.'+(via??key)),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.DigitSetExact.raw_'+key,checked='Peanlib.DigitSetExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
