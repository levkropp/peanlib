import {read,here,run} from '../../tools/environment.mjs';import {writeFileSync,existsSync} from 'node:fs';import {join,delimiter} from 'node:path';const p='.work/nat-greatestfib18/',id=process.argv[2],dir=here(p+'evidence/'+id),env={...process.env,LEAN_PATH:dir+delimiter+process.env.LEAN_PATH,LEAN_SRC_PATH:''},tick=String.fromCharCode(96);
const table={
  "scope_gf_fib_le": [
    [
      "Nat.fib_greatestFib_le",
      "exactFibLe",
      "∀ n : Nat, Peanlib.Compare.fibNat (Peanlib.GreatestFibView.cleanGreatestFib n)≤n",
      "  intro n\n  exact (nleIff _ _).mp (Replay.exportedNegative n (cleanGreatestFib n) (fibNat (cleanGreatestFib n)) (searchGraph Peanlib.Checked.fib_total.exportedNegative n) ((nFibIff Peanlib.Checked.fib_total.exportedNegative (cleanGreatestFib n) (fibNat (cleanGreatestFib n))).mpr rfl))"
    ]
  ],
  "scope_gf_search_mono": [
    [
      "Nat.greatestFib_mono",
      "exactMono",
      "∀ ⦃a b : Nat⦄, a≤b → (Peanlib.GreatestFibView.cleanGreatestFib a)≤(Peanlib.GreatestFibView.cleanGreatestFib b)",
      "  intro a b H\n  exact (nleIff _ _).mp (Replay.exportedNegative a b (cleanGreatestFib a) (cleanGreatestFib b) ((nleIff _ _).mpr H) (searchGraph Peanlib.Checked.fib_total.exportedNegative a) (searchGraph Peanlib.Checked.fib_total.exportedNegative b))"
    ]
  ],
  "scope_gf_search_le": [
    [
      "Nat.le_greatestFib",
      "exactLe",
      "∀ {m n : Nat}, m≤(Peanlib.GreatestFibView.cleanGreatestFib n) ↔ (Peanlib.Compare.fibNat m)≤n",
      "  intro m n\n  have cert := Replay.exportedNegative n (cleanGreatestFib n) m (fibNat m) (searchGraph Peanlib.Checked.fib_total.exportedNegative n) ((nFibIff Peanlib.Checked.fib_total.exportedNegative m (fibNat m)).mpr rfl)\n  constructor\n  · intro H\n    exact (nleIff _ _).mp (fun no=>cert (fun fwd rev=>fwd ((nleIff _ _).mpr H) no))\n  · intro H\n    exact (nleIff _ _).mp (fun no=>cert (fun fwd rev=>rev ((nleIff _ _).mpr H) no))"
    ]
  ],
  "scope_gf_search_lt": [
    [
      "Nat.greatestFib_lt",
      "exactLt",
      "∀ {m n : Nat}, (Peanlib.GreatestFibView.cleanGreatestFib m)<n ↔ m<(Peanlib.Compare.fibNat n)",
      "  intro m n\n  have cert := Replay.exportedNegative m (cleanGreatestFib m) n (fibNat n) (searchGraph Peanlib.Checked.fib_total.exportedNegative m) ((nFibIff Peanlib.Checked.fib_total.exportedNegative n (fibNat n)).mpr rfl)\n  constructor\n  · intro H\n    exact (nltIff _ _).mp (fun no=>cert (fun fwd rev=>fwd ((nltIff _ _).mpr H) no))\n  · intro H\n    exact (nltIff _ _).mp (fun no=>cert (fun fwd rev=>rev ((nltIff _ _).mpr H) no))"
    ]
  ],
  "scope_gf_fib_next": [
    [
      "Nat.lt_fib_greatestFib_add_one",
      "exactNext",
      "∀ n : Nat, n<(Peanlib.Compare.fibNat ((Peanlib.GreatestFibView.cleanGreatestFib n)+1))",
      "  intro n\n  exact (nltIff _ _).mp (Replay.exportedNegative n (cleanGreatestFib n) (fibNat (cleanGreatestFib n+1)) (searchGraph Peanlib.Checked.fib_total.exportedNegative n) ((nFibIff Peanlib.Checked.fib_total.exportedNegative (cleanGreatestFib n+1) (fibNat (cleanGreatestFib n+1))).mpr rfl))"
    ]
  ],
  "scope_gf_fib_self": [
    [
      "Nat.greatestFib_fib",
      "exactFibSelf",
      "∀ {n : Nat}, n≠1 → Peanlib.GreatestFibView.cleanGreatestFib (Peanlib.Compare.fibNat n)=n",
      "  intro n H\n  exact Replay.exportedNegative n (fibNat n) (cleanGreatestFib (fibNat n)) H ((nFibIff Peanlib.Checked.fib_total.exportedNegative n (fibNat n)).mpr rfl) (searchGraph Peanlib.Checked.fib_total.exportedNegative (fibNat n))"
    ]
  ],
  "scope_gf_search_zero": [
    [
      "Nat.greatestFib_eq_zero",
      "exactZero",
      "∀ {n : Nat}, (Peanlib.GreatestFibView.cleanGreatestFib n)=0 ↔ n=0",
      "  intro n\n  have cert := Replay.exportedNegative n (cleanGreatestFib n) (searchGraph Peanlib.Checked.fib_total.exportedNegative n)\n  constructor\n  · intro H\n    exact Decidable.byContradiction (fun no=>cert (fun fwd rev=>no (fwd H)))\n  · intro H\n    exact Decidable.byContradiction (fun no=>cert (fun fwd rev=>no (rev H)))"
    ],
    [
      "Nat.greatestFib_ne_zero",
      "exactNeZero",
      "∀ {n : Nat}, (Peanlib.GreatestFibView.cleanGreatestFib n)≠0 ↔ n≠0",
      "  intro n\n  constructor\n  · intro H e; exact H (exactZero.mpr e)\n  · intro H e; exact H (exactZero.mp e)",
      "exactZero"
    ],
    [
      "Nat.greatestFib_pos",
      "exactPos",
      "∀ {n : Nat}, 0<(Peanlib.GreatestFibView.cleanGreatestFib n) ↔ 0<n",
      "  intro n\n  constructor\n  · intro H; exact Nat.pos_of_ne_zero (fun e=>Nat.ne_of_gt H (exactZero.mpr e))\n  · intro H; exact Nat.pos_of_ne_zero (fun e=>Nat.ne_of_gt H (exactZero.mp e))",
      "exactZero"
    ]
  ],
  "scope_gf_search_residue": [
    [
      "Nat.greatestFib_sub_fib_greatestFib_le_greatestFib",
      "exactResidual",
      "∀ {n : Nat}, n≠0 → (Peanlib.GreatestFibView.cleanGreatestFib (n-(Peanlib.Compare.fibNat (Peanlib.GreatestFibView.cleanGreatestFib n))))≤(Peanlib.GreatestFibView.cleanGreatestFib n)-2",
      "  intro n H\n  let g := cleanGreatestFib n\n  let a := fibNat g\n  let r := n-a\n  let h := cleanGreatestFib r\n  let k := g-2\n  exact (nleIff _ _).mp (Replay.exportedNegative n g a r h k H (searchGraph Peanlib.Checked.fib_total.exportedNegative n) ((nFibIff Peanlib.Checked.fib_total.exportedNegative g (fibNat g)).mpr rfl) ((nsubIff n a r).mpr rfl) (searchGraph Peanlib.Checked.fib_total.exportedNegative r) ((nsubIff g 2 k).mpr rfl))"
    ]
  ]
,

  "scope_gf_fib_strict": [
    [
      "Nat.fib_strictMonoOn",
      "exactStrictOn",
      "∀ ⦃m : Nat⦄, 2≤m → ∀ ⦃n : Nat⦄, 2≤n → m<n → Peanlib.Compare.fibNat m<Peanlib.Compare.fibNat n",
      "  intro m hm n _hn H\n  exact (nltIff _ _).mp (Replay.exportedNegative m n (fibNat m) (fibNat n) ((nleIff _ _).mpr hm) ((nltIff _ _).mpr H) ((nFibIff Peanlib.Checked.fib_total.exportedNegative m _).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative n _).mpr rfl))"
    ]
  ],
  "scope_gf_fib_add_two_strict": [
    [
      "Nat.fib_add_two_strictMono",
      "exactShiftStrict",
      "∀ ⦃m n : Nat⦄, m<n → Peanlib.Compare.fibNat (m+2)<Peanlib.Compare.fibNat (n+2)",
      "  intro m n H\n  exact (nltIff _ _).mp (Replay.exportedNegative m n (fibNat (m+2)) (fibNat (n+2)) ((nltIff _ _).mpr H) ((nFibIff Peanlib.Checked.fib_total.exportedNegative (m+2) _).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative (n+2) _).mpr rfl))"
    ]
  ]
};
const batch=table[id];if(!batch)throw Error('unknown '+id);const inc=read(p+'GFView.lean.inc').replace(/^\uFEFF/,'').split('\n').filter(l=>!l.startsWith('#print axioms')).join('\n');const bridge='import GraphBridge\nimport Mathlib.Data.Nat.Fib.Zeckendorf\n'+inc+'\nnamespace Peanlib.GreatestFibExact\nopen Peanlib.GreatestFibView Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+batch.map(([src,key,sig,body])=>'theorem '+key+' : '+sig+' := by\n'+body+'\n').join('\n')+'end Peanlib.GreatestFibExact\n'+batch.map(([src,key])=>'#print axioms Peanlib.GreatestFibExact.'+key).join('\n')+'\n';writeFileSync(join(dir,'Exact.lean'),bridge);const out=run('lean',['--root=.','-o','Exact.olean','Exact.lean'],{cwd:dir,env});console.log(out);if(out.includes('depends on axioms:'))throw Error('comparison axioms');
for(const [source,key,signature,body,via]of batch){try{const thm='Peanlib.GreatestFibExact.'+key,hook='Peanlib.GreatestFibExact.'+(via??key),probe='import Exact\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+thm+' | throwError "clean missing"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type not defeq"\n  let mut deps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless deps.contains ax.toString do deps := deps.push ax.toString\n  IO.println ((toJson deps).compress)\n';writeFileSync(join(dir,'Probe_'+key+'.lean'),probe);const deps=JSON.parse(run('lean',['Probe_'+key+'.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,actual=norm?thm:'Peanlib.GreatestFibExact.raw_'+key,checked='Peanlib.GreatestFibExact.checked_'+key,mod=norm?'Exact':'Raw_'+key;if(!norm){const raw='import Exact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+source+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+actual+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+thm+'})\n#print axioms '+actual+'\n';writeFileSync(join(dir,mod+'.lean'),raw);const out=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env});if(out!=="'"+actual+"' does not depend on any axioms\n")throw Error(out)}const fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+source+'\n  let proof := '+tick+actual+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo view) := env.find? '+tick+thm+' | throwError "view missing"\n  let some (.thmInfo checkedGraph) := env.find? '+tick+hook+' | throwError "PA graph missing"\n  unless checkedGraph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n'+(via?'  unless view.value.getUsedConstants.contains '+tick+hook+' do throwError "PA proof view missing"\n':'  unless view.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA view export missing"\n')+'  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  let deps ← collectAxioms proof\n  unless deps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'+(norm?'  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+actual+'\n':'  unless clean.value.getUsedConstants.contains '+tick+thm+' do throwError "PA view absent from raw theorem"\n  unless rawDeps.isEmpty do throwError "raw source type dependencies unexpectedly nonempty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let deps2 ← collectAxioms '+tick+checked+'\n  unless deps2.isEmpty do throwError "raw assignment not axiom free"\n#print axioms '+actual+'\n#print axioms '+checked+'\n');const file='Check_'+key+'.lean',report='Check_'+key+'.log';writeFileSync(join(dir,file),fresh);const audit=run('lean',[file],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+actual+"' does not depend on any axioms\n":"'"+actual+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n";if(audit!==expected)throw Error(audit);writeFileSync(join(dir,report),audit);writeFileSync(join(dir,'result_'+key+'.json'),JSON.stringify({id,source,signature,actual,mod,sourceTypeAxioms:deps,freshPath:file,reportPath:report},null,2)+'\n');console.log('EXACT VERIFIED',source,deps)}catch(e){console.log('EXACT MISS',source,String(e).slice(-800))}}
