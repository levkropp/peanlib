from pathlib import Path
import os,subprocess,json,time,sys
D=Path(__file__).resolve().parent;root=D.parents[1];cloud=root.parent;stock=cloud/'toolchains/lean-4.33.1-linux/bin/lean';math=cloud/'mathlib-pinned';paths=[D,math/'.lake/build/lib/lean',*math.glob('.lake/packages/*/.lake/build/lib/lean'),cloud/'peanis-pinned/.lake/build/lib/lean'];env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,paths)),'LEAN_SRC_PATH':''};plan=json.load(open(D/'compile-plan.json'));n=0
for mod in plan['order']:
 if (D/(mod+'.olean')).is_file():continue
 t=time.monotonic();r=subprocess.run([str(stock),'--root=.','-o',mod+'.olean',mod+'.lean'],cwd=D,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=220);(D/(mod+'.log')).write_bytes(r.stdout)
 print('BUILT' if not r.returncode else 'FAIL',mod,round(time.monotonic()-t,2),flush=True)
 if r.returncode:
  print(r.stdout.decode()[-3500:],flush=True);sys.exit(1)
 n+=1
print('complete',len(plan['order']),n,flush=True)
