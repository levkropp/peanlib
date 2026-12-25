"""Source-exact extended power edge laws from existing immutable PA graph receipts."""
from exact import *
P_graph=[
('epow_zero','norm_pow_zero','∀ {x : ENat}, epow x ((0 : Nat) : ENat) = ((1 : Nat) : ENat)','''intro x
  cases x using ENat.recTopCoe
  · rfl
  case coe a => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_pow_zero.original a)'''),
('epow_one','norm_pow_one','∀ {x : ENat}, epow x ((1 : Nat) : ENat) = x','''intro x
  cases x using ENat.recTopCoe
  · rfl
  case coe a => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_pow_one.original a)'''),
('one_epow','norm_one_pow','∀ {y : ENat}, epow ((1 : Nat) : ENat) y = ((1 : Nat) : ENat)','''intro y
  cases y using ENat.recTopCoe
  · rfl
  case coe n => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_one_pow.original n)'''),
('zero_epow','norm_zero_pow','∀ {y : ENat}, y ≠ ((0 : Nat) : ENat) → epow ((0 : Nat) : ENat) y = ((0 : Nat) : ENat)','''intro y hy
  cases y using ENat.recTopCoe
  · rfl
  case coe n =>
    cases n with
    | zero => exact False.elim (hy rfl)
    | succ n => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_zero_pow.original n)'''),
('zero_epow_top','norm_zero_pow','epow ((0 : Nat) : ENat) (⊤ : ENat) = ((0 : Nat) : ENat)','''exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_zero_pow.original 0)''')]
def refs(id):
    p={'task_path':'tasks/'+id+'.json','proof_path':'proofs/'+id+'.json','replay_path':'replays/'+id+'.lean','evidence_path':'evidence/'+id+'.json'}
    evidence=json.loads((repo/p['evidence_path']).read_text(encoding='utf8'))
    assert evidence['theory']=='pa'
    for f in ['task','proof','replay']:assert sh(repo/p[f+'_path'])==evidence['sha256'][f]
    return p,evidence
build=repo/'.work/enat-power/graph';build.mkdir(exist_ok=True,parents=True)
out=root/'graph';out.mkdir(exist_ok=True)
assert (common/'NatPowerCertificates.olean').exists(), 'Compile independent stock PA graph module first'
certs=json.loads((repo/'sources/comparisons.json').read_text(encoding='utf8'))['declarations']
entries=[]
for source,id,statement,proof in P_graph:
  try:
    full='ENat.'+source;alias=source;deps=types[full];assert deps
    prefix='import PowerBridge\nimport NatPowerCertificates\nnamespace Peanlib.ENatPowerExact\nopen Peanlib.ENatBridge Peanlib.ENatPowerBridge\n'
    m='Exact_'+alias;f=out/(m+'.lean');check=out/('Fresh_'+alias+'.lean');log=out/('Fresh_'+alias+'.audit.txt')
    text=prefix+f'theorem {alias} : {statement} := by\n  '+proof+f'\nend Peanlib.ENatPowerExact\n#print axioms Peanlib.ENatPowerExact.{alias}\n'
    write(f,text)
    graph_audit=audit(source,alias,True).replace('`Replay.arithmetic',f'`Peanlib.Checked.{id}.original')
    write(check,'import '+m+'\n'+graph_audit)
    theorem='Peanlib.ENatPowerExact.'+alias;env=[str(build),str(common),mlpath]
    result=run(['--root=.','-o',str(build/(m+'.olean')),f.name],out,env,build/(m+'.log'))
    assert "'"+theorem+"' does not depend on any axioms" in result,result
    fresh=run([check.name],out,env,build/(check.stem+'.log'))
    lines=fresh.strip().splitlines();assert len(lines)==2 and sorted(json.loads(lines[0]))==sorted(deps),fresh
    assert lines[1]=="'"+theorem+"' does not depend on any axioms",fresh
    write(log,fresh.replace('\r\n','\n'))
    p,r=refs(id); support,sr=refs('power_total')
    exact={'theorem':theorem,'comparison_path':rel(f),'comparison_sha256':sh(f),'fresh_import_path':rel(check),'fresh_import_sha256':sh(check),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'source_type_axioms':deps,'normalized':True,'normalized_type':statement,'fresh_check_kind':'kernel_defeq_typed_let','fresh_import_report_path':rel(log),'fresh_import_report_sha256':sh(log)}
    c={**p,'task_sha256':r['sha256']['task'],'proof_sha256':r['sha256']['proof'],'replay_sha256':r['sha256']['replay'],'zero_axiom_declarations':r['zeroAxiomDeclarations'],'kernel':True,'standalone':True,'exact_comparison_status':'scope_exact_import_verified','exact_comparison_test_axioms':[],'exact_import':exact,'supporting_pa_certificates':[{**support,'sha256':sr['sha256']}]}
    files=[repo/'survey/enat/SentinelBridge.lean',root/'PowerBridge.lean',root/'NatPowerCertificates.lean']
    entry={'source':full,'sourceKind':'theorem','encodingRoute':'enat-pow-graph-full-domain','arithmeticStatement':next(k['statement'] for k in certs if k['id']==id),'bridge':theorem,'bridgeFile':rel(f),'bridgeSHA256':sh(f),'bridgeKernelChecked':True,'bridgeAxioms':[],'mathlibTypeAxioms':deps,'normalized':True,'normalizedType':statement,'bridgeDependencies':[{'path':rel(p),'sha256':sh(p),'axioms':[]} for p in files],'paCertificate':c}
    entries.append(entry)
    print('EXACT reused stock PA graph',full,id,flush=True)
  except Exception as exc:print('FAIL',source,str(exc)[-1600:],flush=True)
write(root/'ledger-graph.json',json.dumps({'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':entries},ensure_ascii=False,indent=2)+'\n')

