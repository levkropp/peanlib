from pathlib import Path
import subprocess,os,json
R=Path(__file__).resolve().parent;T=R.parent;h=Path.home()
lean=h/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
native=[T/'slean-direct-refinement-m37-generic',T/'slean-direct-refinement-m30-closure',T/'slean-direct-refinement-m15-iota',T/'slean-peanis-m7-build',T/'lean4lean-m7/.lake/build/lib/lean',T/'lean4lean-m7/.lake/packages/batteries/.lake/build/lib/lean',T/'peanis-stock-replay-core-m11',R]
plain=[R,h/'peanis/.lake/build/lib/lean']
alllogs={}
for m,ps in [(x,plain) for x in ['CompactPA','CompactNegative']]+[(x,native) for x in ['CompactPAReplay','FastNativeEnvelope','ExactRaw','BoundPA','FrameTrie','TrieBoundPA','CompactTransport','TransportGate','NativeNegative']]:
 e={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,ps)),'LEAN_SRC_PATH':''}
 p=subprocess.run([str(lean),'-M','2048',m+'.lean'],cwd=R,env=e,capture_output=True,timeout=120)
 log=p.stdout+p.stderr;(R/(m+'.audit.log')).write_bytes(log)
 assert p.returncode==0,(m,log[-1000:])
 assert b'sorryAx' not in log and b'declaration uses `sorry`' not in log
 if m in ('CompactPA','CompactNegative','CompactPAReplay'):
  assert b'depends on axioms:' not in log
 alllogs[m]=[x for x in log.decode(encoding='utf8',errors='replace').splitlines() if 'axioms' in x]
 print(m,len(alllogs[m]),flush=True)
(R/'AxiomAudits.json').write_text(json.dumps(alllogs,indent=2),encoding='utf8')
