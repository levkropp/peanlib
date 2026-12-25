import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-psub17/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96),F='Peanlib.PartialSubView.cleanPsub',P='Peanlib.PartialSubView.cleanPpred',Fast='Peanlib.PartialSubView.cleanPsubFast';
const table={
  "scope_opt_sub_unique": [
    [
      "Nat.psub'_eq_psub",
      "exactFast",
      "∀ m n : Nat, Peanlib.PartialSubView.cleanPsubFast m n=Peanlib.PartialSubView.cleanPsub m n",
      "  intro m n\n  apply codesFromPair\n  exact Replay.exportedNegative m n (tag (cleanPsubFast m n)) (value (cleanPsubFast m n)) (tag (cleanPsub m n)) (value (cleanPsub m n)) (psubFastGraph m n) (psubGraph m n)"
    ]
  ],
  "scope_opt_sub_some": [
    [
      "Nat.psub_eq_some",
      "exactSome",
      "∀ {m n k : Nat}, Peanlib.PartialSubView.cleanPsub m n=some k ↔ k+n=m",
      "  intro m n k\n  let o := cleanPsub m n\n  have cert := Replay.exportedNegative m n (tag o) (value o) k (psubGraph m n)\n  constructor\n  · intro H\n    exact Decidable.byContradiction (fun no=>cert (fun fwd _=>no (fwd (fun deny=>deny (congrArg tag H) (congrArg value H)))))\n  · intro H\n    apply codesFromPair\n    intro no\n    exact cert (fun _ rev=>rev H no)"
    ],
    [
      "Nat.ppred_eq_some",
      "exactPredSome",
      "∀ {m n : Nat}, Peanlib.PartialSubView.cleanPpred n=some m ↔ Nat.succ m=n",
      "  intro m n\n  exact exactSome (m:=n) (n:=1) (k:=m)",
      "exactSome"
    ]
  ],
  "scope_opt_sub_none": [
    [
      "Nat.psub_eq_none",
      "exactNone",
      "∀ {m n : Nat}, Peanlib.PartialSubView.cleanPsub m n=none ↔ m<n",
      "  intro m n\n  let o := cleanPsub m n\n  have cert := Replay.exportedNegative m n (tag o) (value o) (psubGraph m n)\n  constructor\n  · intro H\n    exact (nltIff _ _).mp (fun no=>cert (fun fwd _=>fwd (congrArg tag H) no))\n  · intro H\n    exact tagNone o (Decidable.byContradiction (fun no=>cert (fun _ rev=>no (rev ((nltIff _ _).mpr H)))))"
    ],
    [
      "Nat.ppred_eq_none",
      "exactPredNone",
      "∀ {n : Nat}, Peanlib.PartialSubView.cleanPpred n=none ↔ n=0",
      "  intro n\n  constructor\n  · intro H\n    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (exactNone.mp H))\n  · intro H\n    exact exactNone.mpr (H.symm ▸ Nat.zero_lt_one)",
      "exactNone"
    ]
  ],
  "scope_opt_sub_getd": [
    [
      "Nat.sub_eq_psub",
      "exactSubGetD",
      "∀ (m n : Nat), m-n=(Peanlib.PartialSubView.cleanPsub m n).getD 0",
      "  intro m n\n  rw [optGetD]\n  exact (Replay.exportedNegative m n (tag (cleanPsub m n)) (value (cleanPsub m n)) (m-n) (psubGraph m n) ((nsubIff _ _ _).mpr rfl)).symm"
    ],
    [
      "Nat.pred_eq_ppred",
      "exactPredGetD",
      "∀ n : Nat, Nat.pred n=(Peanlib.PartialSubView.cleanPpred n).getD 0",
      "  intro n\n  exact exactSubGetD n 1",
      "exactSubGetD"
    ]
  ],
  "scope_opt_sub_eq_sub": [
    [
      "Nat.psub_eq_sub",
      "exactSubSome",
      "∀ {m n : Nat}, n≤m → Peanlib.PartialSubView.cleanPsub m n=some (m-n)",
      "  intro m n H\n  apply codesFromPair\n  exact Replay.exportedNegative m n (tag (cleanPsub m n)) (value (cleanPsub m n)) (m-n) (psubGraph m n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr H)"
    ],
    [
      "Nat.ppred_eq_pred",
      "exactPredSome",
      "∀ {n : Nat}, 0<n → Peanlib.PartialSubView.cleanPpred n=some (Nat.pred n)",
      "  intro n H\n  exact exactSubSome (m:=n) (n:=1) H",
      "exactSubSome"
    ]
  ],
  "scope_opt_sub_zero": [
    [
      "Nat.psub_zero",
      "exactSubZero",
      "∀ {m : Nat}, Peanlib.PartialSubView.cleanPsub m 0=some m",
      "  intro m\n  apply codesFromPair\n  exact Replay.exportedNegative m (tag (cleanPsub m 0)) (value (cleanPsub m 0)) (psubGraph m 0)"
    ]
  ],
  "scope_opt_pred_zero": [
    [
      "Nat.ppred_zero",
      "exactPredZero",
      "Peanlib.PartialSubView.cleanPpred 0=none",
      "  apply codesFromPair\n  exact Replay.exportedNegative (tag (cleanPpred 0)) (value (cleanPpred 0)) (ppredGraph 0)"
    ]
  ],
  "scope_opt_pred_succ": [
    [
      "Nat.ppred_succ",
      "exactPredSucc",
      "∀ {n : Nat}, Peanlib.PartialSubView.cleanPpred (Nat.succ n)=some n",
      "  intro n\n  apply codesFromPair\n  exact Replay.exportedNegative n (tag (cleanPpred (Nat.succ n))) (value (cleanPpred (Nat.succ n))) (ppredGraph (Nat.succ n))"
    ]
  ],
  "scope_opt_sub_compose": [
    [
      "Nat.psub_add",
      "exactCompose",
      "∀ m n k : Nat, Peanlib.PartialSubView.cleanPsub m (n+k)=(Peanlib.PartialSubView.cleanPsub m n >>= fun j => Peanlib.PartialSubView.cleanPsub j k)",
      "  intro m n k\n  let first := cleanPsub m n\n  let second := cleanPsub (value first) k\n  let out := cleanPsub m (n+k)\n  have cert := Replay.exportedNegative m n k (tag first) (value first) (tag second) (value second) (tag out) (value out) (psubGraph m n) (psubGraph (value first) k) (psubGraph m (n+k))\n  change out=(first >>= fun j=>cleanPsub j k)\n  cases h : first with\n  | none =>\n    have ht : tag first=0 := by rw [h];rfl\n    change out=none\n    exact codesFromPair out none (fun no=>cert (fun fwd _=>fwd ht no))\n  | some j =>\n    have ht : tag first=1 := by rw [h];rfl\n    have he : second=cleanPsub j k := by change cleanPsub (value first) k=cleanPsub j k;rw [h];rfl\n    change out=cleanPsub j k\n    exact (codesFromPair out second (fun no=>cert (fun _ rev=>rev ht no))).trans he"
    ],
    [
      "Nat.psub_succ",
      "exactSucc",
      "∀ {m n : Nat}, Peanlib.PartialSubView.cleanPsub m (Nat.succ n)=(Peanlib.PartialSubView.cleanPsub m n >>= Peanlib.PartialSubView.cleanPpred)",
      "  intro m n\n  exact exactCompose m n 1",
      "exactCompose"
    ]
  ]
};
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'OptSubView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.PSub\n'+inc+'\nnamespace Peanlib.PartialSubExact\nopen Peanlib.PartialSubView Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.PartialSubExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.PartialSubExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.PartialSubExact.'+key,hook='Peanlib.PartialSubExact.'+(via??key),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.PartialSubExact.raw_'+key,checked='Peanlib.PartialSubExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
