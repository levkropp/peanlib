import hashlib,json,os,pathlib,subprocess,time,re,statistics,sys
from pathlib import Path
root=Path(__file__).resolve().parent
stock=(root/'../../toolchains/lean-4.33.1-linux/bin/lean').resolve()
slean=(root/'../toolchain/slean-4.33.1-slean.1.16.0-linux/bin/lean').resolve()
tools={'stock':stock,'slean':slean}
assert all(p.is_file() for p in tools.values())
out=root/'bench-results'; out.mkdir(exist_ok=True)
mods=['Replay','Data','Quote','Topological','VerifierCore','BoundStream','AuthorizedCarryTarget','DirectEmitter','SharedEmitter']
workloads={'old':'OldCarryReceipt','direct':'SharedFreshStandalone'}
affinity=['taskset','-c','0-4']
baseenv=dict(os.environ)
for k in ['LEAN_PATH','LEAN_SRC_PATH']: baseenv.pop(k,None)
baseenv['SLEAN_CDN']='0'
def version(p,arg):
 r=subprocess.run([str(p),arg],env=baseenv,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 return {'exit':r.returncode,'out':r.stdout.strip()}
provenance={}
for kind,p in tools.items():
 provenance[kind]={'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'version':version(p,'--version'),'slean_version':version(p,'--slean-version'),'prefix':version(p,'--print-prefix')}
 assert '4.33.1' in provenance[kind]['version']['out']
 assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in provenance[kind]['version']['out']
assert provenance['slean']['slean_version']['exit']==0 and 'slean 1.16.0' in provenance['slean']['slean_version']['out']
assert provenance['stock']['slean_version']['exit']!=0
print(json.dumps(provenance,indent=2),flush=True)
source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(root.glob('*.lean'))}
source_hashes['candidate.stream']=hashlib.sha256((root/'candidate.stream').read_bytes()).hexdigest()
assert source_hashes['candidate.stream']=='ec88482b27e9de2b981d477109c965565d8c83dec986c5a0ff38cda2cb86e516'
assert source_hashes['Replay.lean']=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
record={'provenance':provenance,'source_hashes':source_hashes,'affinity':'0-4','memory_mib':4096,'heartbeats':10000000,'cdn':'disabled','setup':[], 'runs':[]}
def save():(out/'results.json').write_text(json.dumps(record,indent=2))
def invoke(kind,mod,ofile,tag,timeout=180):
 p=tools[kind]; build=out/kind; build.mkdir(exist_ok=True)
 env=dict(baseenv,LEAN_PATH=str(build),LEAN_SRC_PATH='')
 log=build/(tag+'.stdout'); err=build/(tag+'.stderr'); timing=build/(tag+'.time')
 cmd=['timeout','--signal=TERM','--kill-after=5s',str(timeout),*affinity,str(p),'-M','4096','-T','10000000','-o',str(ofile),mod+'.lean']
 t=time.perf_counter()
 with log.open('wb') as f,err.open('wb') as e:
  proc=subprocess.Popen(cmd,cwd=root,env=env,stdout=f,stderr=e)
  _,status,usage=os.wait4(proc.pid,0)
  code=os.waitstatus_to_exitcode(status); proc.returncode=code
 seconds=time.perf_counter()-t
 timing.write_text(f'wall={seconds:.6f} rss_kb={usage.ru_maxrss} user={usage.ru_utime:.4f} sys={usage.ru_stime:.4f} exit={code}\n')
 stdout=log.read_text(errors='replace'); stderr=err.read_text(errors='replace'); tlog=timing.read_text(errors='replace').strip() if timing.exists() else ''
 axioms=[line for line in stdout.splitlines() if 'does not depend on any axioms' in line or 'depends on axioms' in line]
 m1=re.search(r'decoded exact target-certificate (\d+)ms',stdout)
 m2=re.search(r'shared proof expression emit (\d+)ms, interned nodes (\d+)',stdout)
 m3=re.search(r'stock kernel addDecl (\d+)ms; total (\d+)ms',stdout)
 result={'toolchain':kind,'module':mod,'tag':tag,'exit':code,'wall_seconds':seconds,'time':tlog,'axiom_audit':axioms,'stdout_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'stderr':stderr,'stages_ms':{'decode':int(m1.group(1)),'emit':int(m2.group(1)),'nodes':int(m2.group(2)),'addDecl':int(m3.group(1)),'total':int(m3.group(2))} if m1 and m2 and m3 else None}
 print(kind,tag,code,round(seconds,3),tlog,result['stages_ms'],f'axioms={len(axioms)}',flush=True)
 if code!=0: print(stdout[-3000:],stderr[-3000:],flush=True)
 return result
# Separate build roots; never import from the other toolchain.
for kind in ['stock','slean']:
 build=out/kind; build.mkdir(exist_ok=True)
 for mod in mods:
  r=invoke(kind,mod,build/(mod+'.olean'),'setup-'+mod)
  record['setup'].append(r);save()
  if r['exit']!=0:
   print('setup failed',kind,mod,flush=True);sys.exit(1)
# Four fresh processes per workload/toolchain in balanced ABBA/BAAB order.
order=['stock','slean','slean','stock','slean','stock','stock','slean']
for w,mod in workloads.items():
 for i,kind in enumerate(order,1):
  tag=f'{w}-{i:02d}'
  r=invoke(kind,mod,out/kind/(tag+'.olean'),tag)
  record['runs'].append(r);save()
  if r['exit']!=0: print('run failed; retaining failure',kind,w,i,flush=True)
summary={}
for w,mod in workloads.items():
 summary[w]={}
 for k in tools:
  rs=[r for r in record['runs'] if r['module']==mod and r['toolchain']==k]
  good=[r for r in rs if r['exit']==0]
  summary[w][k]={'n':len(rs),'successes':len(good),'median_wall_seconds':statistics.median([r['wall_seconds'] for r in good]) if good else None,'medians_stages_ms':{key:statistics.median([r['stages_ms'][key] for r in good if r['stages_ms']]) for key in ['decode','emit','addDecl','total','nodes']} if good and all(r['stages_ms'] for r in good) else None}
record['summary']=summary;save(); print(json.dumps(summary,indent=2),flush=True)

