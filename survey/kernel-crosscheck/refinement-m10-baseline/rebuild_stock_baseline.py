import hashlib,os,subprocess,sys
from pathlib import Path
peanis=Path(sys.argv[1]); exporter=Path(sys.argv[2]); baseline=Path(sys.argv[3])
def run(args,cwd,env=None):
 p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert p.returncode==0,p.stdout.decode(errors='replace')
 return p.stdout
assert run(['git','rev-parse','HEAD'],peanis).decode().strip()=='eeb77c79c5cb80abfa709301af9cc02f0c346081'
assert run(['git','rev-parse','HEAD'],exporter).decode().strip()=='15f6055e299ad5b89345e533cc2192f4cc00f659'
assert run(['git','status','--short','--untracked-files=no'],peanis)==b''
assert run(['git','status','--short','--untracked-files=no'],exporter)==b''
print('STOCK_PEANIS_PIN eeb77c79c5cb80abfa709301af9cc02f0c346081')
print('STOCK_EXPORTER_PIN 15f6055e299ad5b89345e533cc2192f4cc00f659')
v=run(['lean','+leanprover/lean4:v4.33.1','--version'],peanis).decode().strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v or '819816b2e0' in v
print(v)
print(run(['lake','+leanprover/lean4:v4.33.1','build'],exporter).decode().strip())
print(run(['lake','+leanprover/lean4:v4.33.1','build','Examples'],peanis).decode().strip())
env=os.environ.copy()
env['LEAN_PATH']=str(peanis/'.lake/build/lib/lean')
prefix=run(['lean','+leanprover/lean4:v4.33.1','--print-prefix'],peanis).decode().strip()
env['PATH']=str(Path(prefix)/'bin')+os.pathsep+env['PATH']
exe=exporter/'.lake/build/bin/lean4export.exe'
p=subprocess.run([str(exe),'Examples','--','Examples.zero_add'],cwd=peanis,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
assert p.returncode==0,p.stderr
assert p.stdout==baseline.read_bytes()
h=hashlib.sha256(p.stdout).hexdigest()
assert h=='1a842a8295e119978c875a4fc8b43ba05c8a4dcade895b54aec054b351773a33'
print('STOCK_EXPORT_EXACT_BYTES',len(p.stdout),h)
print(run(['lake','+leanprover/lean4:v4.33.1','env','lean','AuditFixedBaseline.lean'],peanis).decode().strip())

