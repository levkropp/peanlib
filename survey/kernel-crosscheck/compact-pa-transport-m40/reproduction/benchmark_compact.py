from pathlib import Path
import os,subprocess,time,json,re,hashlib,shutil,statistics,sys
R=Path(__file__).resolve().parent;T=R.parent;home=Path.home();P=home/'peanlib'
old=T/'slean-direct-refinement-m35-genuine';m37=T/'slean-direct-refinement-m37-generic';worker=T/'slean-typing-refinement-m31/target/release/examples'
lean=home/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe';exporter=T/'stock-lean4export-v433/.lake/build/bin/lean4export.exe'
replay=T/'peanis-stock-replay-core-m11'
deps=[m37,T/'slean-direct-refinement-m30-closure',T/'slean-direct-refinement-m15-iota',T/'slean-peanis-m7-build',T/'lean4lean-m7/.lake/build/lib/lean',T/'lean4lean-m7/.lake/packages/batteries/.lake/build/lib/lean',replay,R]
base={**os.environ,'LEAN_SYSROOT':str(lean.parent.parent),'PATH':str(lean.parent)+os.pathsep+os.environ['PATH'],'LEAN_SRC_PATH':''}
gencfg={**base,'LEAN_PATH':str(R)+os.pathsep+str(home/'peanis/.lake/build/lib/lean')}
cases={
 'First':dict(id='product_no_zero_right',module='GenuineReceipt',src=old/'GenuineReceipt.lean',wire=old/'Genuine.ndjson',trace=old/'Genuine.trace',native=worker/'m35_receipt_worker.exe',stockpaths=[old]),
 'Second':dict(id='signed_cancel_offset',module='SecondReceipt',src=m37/'SecondReceipt.lean',wire=m37/'Second.ndjson',trace=m37/'Second.trace',native=worker/'m37_receipt_worker.exe',stockpaths=[m37,old])}
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def run(label,args,cwd,env,binary=None):
 t=time.perf_counter();log=cwd/(label+'.log')
 with log.open('wb') as err:
  if binary is not None:
   with binary.open('wb') as out:p=subprocess.run([str(a) for a in args],cwd=cwd,env=env,stdout=out,stderr=err,timeout=240)
  else:p=subprocess.run([str(a) for a in args],cwd=cwd,env=env,stdout=err,stderr=subprocess.STDOUT,timeout=240)
 ms=(time.perf_counter()-t)*1000
 assert p.returncode==0,(label,p.returncode,log.read_text(encoding='utf8',errors='replace')[-1800:])
 return ms
def capture(log,pattern,keys):
 text=log.read_text(encoding='utf8',errors='replace')
 m=re.search(pattern,text);assert m,(log,pattern,text[-500:])
 return {k:float(v) for k,v in zip(keys,m.groups())}
# Generate final exact same proof source wrapper using the actual general
# TransportGate.acceptPacket API, not manually staged surrogate.
for tag,c in cases.items():
 src=(R/(tag+'Runtime.lean')).read_text(encoding='utf8').replace('import TrieBoundPA','import TransportGate')
 src=src.replace(f'namespace {tag}Runtime',f'namespace {tag}FullGate').replace(f'end {tag}Runtime',f'end {tag}FullGate')
 start=src.index(' let t0 ← IO.monoMsNow');end=src.index('\ntheorem paProof',start)
 w,h=sha(c['wire']),sha(c['trace'])
 src=src[:start]+f''' let t0 ← IO.monoMsNow
 let bytes ← IO.FS.readFile "Candidate.compact.json"
 let .ok _ := TransportGate.acceptPacket "{w}" "{h}" bytes nativeName exactFormula {tag}Plan.rows {tag}Plan.root | throwError "actual transport gate refused"
 let t1 ← IO.monoMsNow
 logInfo m!"actual transport acceptance API completed in {{t1-t0}}ms; exact independent PA proof follows"'''+src[end:]
 (R/(tag+'FullGate.lean')).write_text(src,encoding='utf8')
out=R/'PairedCompactBenchmark';out.mkdir(exist_ok=True)
results=[]
rounds=int(sys.argv[1]) if len(sys.argv)>1 else 3
for n in range(1,rounds+1):
 for tag,c in (list(cases.items()) if n%2 else list(reversed(list(cases.items())))):
  d=out/f'{tag}-{n}';stockdir=d/'stock';gatedir=d/'gate';stockdir.mkdir(parents=True);gatedir.mkdir()
  stock={**base,'LEAN_PATH':os.pathsep.join(map(str,[stockdir,*c['stockpaths'],replay]))}
  gated={**base,'LEAN_PATH':os.pathsep.join(map(str,[gatedir,*deps]))}
  data={}
  stocksrc=stockdir/(c['module']+'.lean');shutil.copyfile(c['src'],stocksrc)
  data['stock_direct_ms']=run('stock_direct',[lean,'-M','2048','-o',stockdir/(c['module']+'.olean'),stocksrc],stockdir,stock)
  data.update(capture(stockdir/'stock_direct.log',r'shared nodes (\d+), emit (\d+)ms, stock addDecl (\d+)ms',['stock_nodes','stock_emit_internal_ms','stock_kernel_internal_ms']))
  assert f"'{c['module']}.directProof' does not depend on any axioms" in (stockdir/'stock_direct.log').read_text(encoding='utf8')
  wire=gatedir/'Candidate.ndjson'
  data['stock_export_ms']=run('stock_export',[exporter,c['module'],'--',c['module']+'.directProof'],stockdir,stock,binary=wire)
  assert sha(wire)==sha(c['wire'])
  trace=gatedir/'Native.trace'
  native={**base,'M23_TRACE':str(trace),'SLEAN_RESEARCH_IOTA_TRACE':'1'}
  data['native_worker_ms']=run('native_worker',[c['native'],wire],gatedir,native)
  assert sha(trace)==sha(c['trace'])
  data.update(capture(gatedir/'native_worker.log',r'setup_ms=([0-9.]+) check_ms=([0-9.]+)',['native_setup_ms','native_check_ms']))
  adapted=gatedir/'Candidate.lean'
  data['adapter_ms']=run('adapter',[sys.executable,R/'adapt_compact.py',wire,trace,adapted,tag],gatedir,gated)
  assert sha(adapted)==sha(m37/(tag+'TraceData.lean'))
  assert sha(gatedir/'Candidate.compact.json')==sha(R/(tag+'Transport.compact.json'))
  t0=time.perf_counter()
  ev=json.loads((P/'evidence'/f"{c['id']}.json").read_text(encoding='utf8'))
  assert ev['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081' and ev['theory']=='pa'
  receipt={'task':P/'tasks'/f"{c['id']}.json",'proof':P/'proofs'/f"{c['id']}.json",'replay':P/'replays'/f"{c['id']}.lean"}
  assert all(sha(f)==ev['sha256'][k] for k,f in receipt.items())
  rs=receipt['replay'].read_text(encoding='utf8')
  a=re.search(r'def target : Peanis.Form :=\s*(peanis_table% "[^"]+")',rs)
  b=re.search(r'(?:noncomputable )?def certificate : Peanis.Proof :=\s*(peanis_table% "[^"]+")',rs)
  assert a and b
  original='import Replay\nnamespace '+tag+'OriginalData\nset_option maxRecDepth 65536\ndef target : Peanis.Form :=\n  '+a[1]+'\ndef certificate : Peanis.Proof :=\n  '+b[1]+'\nend '+tag+'OriginalData\n'
  (gatedir/(tag+'OriginalDataR.lean')).write_text(original,encoding='utf8')
  assert sha(gatedir/(tag+'OriginalDataR.lean'))==sha(R/(tag+'OriginalDataR.lean'))
  data['receipt_binding_ms']=(time.perf_counter()-t0)*1000
  data['task_authority_generator_ms']=run('authority_gen',[lean,'-M','2048','--run',R/'GeneratePlan.lean','authority',receipt['task'],gatedir/(tag+'Task.lean'),tag+'Task'],gatedir,gencfg)
  data['compact_plan_generator_ms']=run('compact_plan_gen',[lean,'-M','2048','--run',R/'GeneratePlan.lean','plan',receipt['proof'],gatedir/(tag+'Plan.lean'),tag+'Plan'],gatedir,gencfg)
  t0=time.perf_counter()
  for suffix,repl in [('Task','Replay'),('Plan','CompactPAReplay')]:
   text=(gatedir/(tag+suffix+'.lean')).read_text(encoding='utf8').split('\n')
   text[0]='import '+repl
   (gatedir/(tag+suffix+'R.lean')).write_text('\n'.join(text),encoding='utf8')
   assert sha(gatedir/(tag+suffix+'R.lean'))==sha(R/(tag+suffix+'R.lean'))
  data['plan_source_binding_ms']=(time.perf_counter()-t0)*1000
  for suffix in ['TaskR','OriginalDataR','PlanR']:
   module=tag+suffix
   data[suffix+'_stock_compile_ms']=run(suffix+'_compile',[lean,'-M','2048','-o',gatedir/(module+'.olean'),gatedir/(module+'.lean')],gatedir,gated)
  gate=gatedir/(tag+'FullGate.lean');shutil.copyfile(R/gate.name,gate)
  data['compact_gate_stock_wall_ms']=run('compact_gate',[lean,'-M','2048','-o',gatedir/(tag+'FullGate.olean'),gate],gatedir,gated)
  data.update(capture(gatedir/'compact_gate.log',r'actual transport acceptance API completed in (\d+)ms',['compact_gate_internal_ms']))
  log=(gatedir/'compact_gate.log').read_text(encoding='utf8')
  for theorem in ['exactTarget','exactCertificate','paProof','verified']:
   assert f"'{tag}FullGate.{theorem}' does not depend on any axioms" in log
  assert 'original native proof absent' in log
  stage_keys=['stock_direct_ms','stock_export_ms','native_worker_ms','adapter_ms','receipt_binding_ms','task_authority_generator_ms','compact_plan_generator_ms','plan_source_binding_ms','TaskR_stock_compile_ms','OriginalDataR_stock_compile_ms','PlanR_stock_compile_ms','compact_gate_stock_wall_ms']
  data['full_compact_pipeline_ms']=sum(data[k] for k in stage_keys)
  row={'tag':tag,'round':n,'wireSHA256':sha(wire),'traceSHA256':sha(trace),'compactSHA256':sha(gatedir/'Candidate.compact.json'),'planSHA256':sha(gatedir/(tag+'PlanR.lean')),'proofInputSHA256':sha(receipt['proof']),'taskInputSHA256':sha(receipt['task']),**data}
  results.append(row);print(json.dumps(row),flush=True)
  (out/'raw.json').write_text(json.dumps(results,indent=2),encoding='utf8')
medians={tag:{k:statistics.median(x[k] for x in results if x['tag']==tag) for k in results[0] if k.endswith('_ms')} for tag in cases}
(out/'medians.json').write_text(json.dumps(medians,indent=2),encoding='utf8')
print(json.dumps(medians),flush=True)
