import subprocess,hashlib,os
from pathlib import Path
root=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-stock-baseline-m10')
inputs=Path(r'C:\Users\Med\peanlib\.work\nat-roots13\unverified-carry')
out=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-target-only-m13');out.mkdir(exist_ok=True)
for n in ['task.json','draft.json','proof.json']:
 data=(inputs/n).read_bytes();(out/n).write_bytes(data);print(n,len(data),hashlib.sha256(data).hexdigest())
env=os.environ.copy();env['PATH']=str(Path(r'C:\Users\Med\.elan\toolchains\leanprover--lean4---v4.33.1\bin'))+os.pathsep+env['PATH']
exe=root/'.lake/build/bin/peanis.exe'
p=subprocess.run([str(exe),'emit',str(out/'proof.json'),str(out/'task.json')],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
print('Peanis emit only (no candidate Lean compile):',p.returncode,'bytes',len(p.stdout),'stderr',p.stderr.decode(errors='replace'))
assert p.returncode==0,p.stdout[:2000]
assert b'def certificate : Peanis.Proof' in p.stdout
(out/'UncompiledReplay.lean.txt').write_bytes(p.stdout)
print('Uncompiled emitted source sha256',hashlib.sha256(p.stdout).hexdigest())

