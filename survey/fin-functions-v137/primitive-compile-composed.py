"""Independent stock compile of all exact mixed-linked PA modules; no production binaries."""
import argparse,concurrent.futures,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('sources',type=Path);p.add_argument('build',type=Path);p.add_argument('--lean',required=True);p.add_argument('--jobs',type=int,default=1);p.add_argument('--memory-mib',type=int,default=8192);a=p.parse_args()
 assert 1<=a.jobs<=4 and 4096<=a.memory_mib<=16384
 src=a.sources.resolve();build=a.build.resolve();assert src!=build
 build.mkdir(parents=True,exist_ok=True)
 idx=json.loads((src/'component-index.json').read_text('utf8'));prelude=json.loads((src/'composition-prelude.json').read_text('utf8'))
 assert len([k for k in idx if idx[k]['replay_path']==idx[k]['linked_path']])==1
 anchor=next(k for k,d in idx.items() if d['replay_path']==d['linked_path'])
 version=subprocess.run([a.lean,'--version'],capture_output=True,text=True,check=True).stdout
 assert re.search(r'version 4\.33\.1,',version),version
 def compile_file(source,module,expected,empty=False):
  dst=build/module;shutil.copyfile(source,dst)
  env=dict(os.environ,LEAN_PATH='' if empty else str(build),LEAN_SRC_PATH='')
  proc=subprocess.run([a.lean,'-M',str(a.memory_mib),'--root=.','-o',str(Path(module).with_suffix('.olean')),module],cwd=build,env=env,capture_output=True,timeout=1800)
  log=proc.stdout.decode('utf8').replace('\r\n','\n')+proc.stderr.decode('utf8').replace('\r\n','\n')
  (build/Path(module).with_suffix('.log')).write_text(log,encoding='utf8',newline='\n')
  if proc.returncode or 'depends on axioms:' in log:raise RuntimeError(module+': stock compile failed '+log[-1600:])
  for n in expected:assert ("'"+n+"' does not depend on any axioms\n") in log,module+' missing audit '+n
  print(module, 'all expected zero axioms', flush=True)
  return log
 names=lambda d,m:[n.replace('Replay.',m+'.',1) for n in d['zero_axiom_declarations']]
 d=idx[anchor];source=src/anchor/'Replay.lean';assert sha(source)==d['linked_sha256']
 compile_file(source,'Replay.lean',d['zero_axiom_declarations'],True)
 h=prelude['legacyBlock'];helper=src/Path(h['path']).name;assert sha(helper)==h['sha256']
 helper_names=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
 log=compile_file(helper,'LegacyBlockSupport.lean',helper_names)
 actual=src/Path(h['audit_report_path']).name;actual.write_text(log,encoding='utf8',newline='\n');assert sha(actual)==h['audit_report_sha256']
 def one(item):
  k,d=item;source=src/Path(d['linked_path']).name;assert sha(source)==d['linked_sha256']
  return compile_file(source,source.name,names(d,source.stem))
 # Every nonanchor linked block imports only the already stock-checked
 # identical Replay core, optionally the already checked legacy helper.
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  list(pool.map(one,((k,d) for k,d in idx.items() if k!=anchor)))
 formal_names=['PrimitiveFormal.'+n for n in [(('full' if k=='terminal' else k)+'Derivation') for k,d in idx.items() if d['dependencyKeys']]+['fullTargetExact','fullPA','exportedNegative']]
 log=compile_file(src/'PrimitiveFormal.lean','PrimitiveFormal.lean',formal_names)
 (src/'PrimitiveFormal.log').write_text(log,encoding='utf8',newline='\n')
 print('Full unconditional formal Derives proof stock-checked; no source exact credit yet.')
if __name__=='__main__':main()

