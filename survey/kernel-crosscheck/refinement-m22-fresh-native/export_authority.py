import subprocess,os,hashlib
from pathlib import Path
root=Path.cwd()
exe=Path(r'C:\Users\Med\AppData\Local\Temp\stock-lean4export-v433\.lake\build\bin\lean4export.exe')
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(root),r'C:\Users\Med\AppData\Local\Temp\peanis-restricted-verifier-m12',r'C:\Users\Med\AppData\Local\Temp\peanis-stock-replay-core-m11'])
env['PATH']=str(Path(r'C:\Users\Med\.elan\toolchains\leanprover--lean4---v4.33.1\bin'))+os.pathsep+env['PATH']
p=subprocess.run([str(exe),'AuthorizedStatement','--','AuthorizedPAFresh.exact_statement'],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
print('exit',p.returncode,'bytes',len(p.stdout),'sha256',hashlib.sha256(p.stdout).hexdigest(),'stderr',p.stderr.decode(errors='replace'))
assert p.returncode==0 and p.stdout.startswith(b'{"meta":')
(root/'AuthorizedAuthority.ndjson').write_bytes(p.stdout)


