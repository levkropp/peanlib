import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-digits-last28/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96);
const table={scope_dl_last_bundled:[
 ['Nat.getLast_digit_ne_zero','exactNonzero','∀ b : Nat, ∀ {n : Nat}, ∀ H : n≠0, (cleanDigits b n).getLast (cleanDigitsNonempty b n H)≠0',`  intro b n H
  cases b with
  | zero =>
    cases n with
    | zero => exact False.elim (H rfl)
    | succ n => intro e; cases e
  | succ b =>
    cases b with
    | zero =>
      cases n with
      | zero => exact False.elim (H rfl)
      | succ n => exact fun e=>Nat.noConfusion ((lastReplicateOne n (cleanDigitsNonempty 1 (n+1) H)).symm.trans e)
    | succ b =>
      let a := b+2
      have hb : 2≤a := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      let l := (cleanDigits a n).length
      let k := l-1
      let p := Nat.pow a k
      let q := n/p
      let r := q%a
      have hl : k+1=l := lastPred (cleanDigits a n) (cleanDigitsNonempty a n H)
      have he := lastValue a n hb (cleanDigitsNonempty a n H)
      intro deny
      apply Replay.exportedNegative
      intro power pair
      apply pair
      intro law drop
      exact law a n l k p q r ((nleIff _ _).mpr hb) H (digitLengthGraph power a n) hl
        ((nPowerIff power a k p).mpr rfl) ((ndivIff n p q).mpr rfl) ((nmodIff q a r).mpr rfl)
        (he.symm.trans deny)`],
 ['Nat.digits_getLast','exactDrop','∀ {b : Nat}, ∀ n : Nat, 1<b → ∀ (p : cleanDigits b n≠[]) (q : cleanDigits b (n/b)≠[]), (cleanDigits b n).getLast p=(cleanDigits b (n/b)).getLast q',`  intro b n hb H G
  let z := n/b
  let k := (cleanDigits b z).length-1
  have hn : n≠0 := by intro e; cases e; exact H (cleanDigitsZero b)
  have hk := lastPred (cleanDigits b z) G
  have hi : (cleanDigits b n).length-1=k+1 := by
    rw [cleanDigitsStepEq hb (Nat.pos_of_ne_zero hn)]
    exact hk.symm
  let p := Nat.pow b k
  let p' := Nat.pow b (k+1)
  let q := z/p
  let q' := n/p'
  have eh := (lastValue b n hb H).trans (congrArg (fun t=>n/(Nat.pow b t)%b) hi)
  have et := lastValue b z hb G
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro power pair
  apply pair
  intro law drop
  have cert := drop b n z k p p' q q' (q'%b) (q%b) ((nleIff _ _).mpr hb)
    ((nPowerIff power b k p).mpr rfl) ((nPowerIff power b (k+1) p').mpr rfl)
    ((ndivIff n b z).mpr rfl) ((ndivIff z p q).mpr rfl) ((ndivIff n p' q').mpr rfl)
    ((nmodIff q' b (q'%b)).mpr rfl) ((nmodIff q b (q%b)).mpr rfl)
  exact deny (eh.trans (cert.trans et.symm))`]
]}
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'DigitLastView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.Digits.Lemmas\n'+inc+'\nnamespace Peanlib.DigitLastExact\nopen Peanlib.ScopeListSum Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.DigitLastExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.DigitLastExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.DigitLastExact.'+key,hook='Peanlib.DigitLastExact.'+(via??key),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.DigitLastExact.raw_'+key,checked='Peanlib.DigitLastExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
