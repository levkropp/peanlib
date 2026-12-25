import hashlib,sys,subprocess,tempfile
from pathlib import Path
root=Path(__file__).parent
raw=(root/'fresh.trace').read_bytes()
changes={
 'wrong argument inferred type':(b'P 57 22 0 0\n',b'P 57 22 7 0\n'),
 'wrong expected declaration type':(b'F 3399 24876 125 125\n',b'F 3399 24876 126 125\n'),
}
for line in raw.splitlines(keepends=True):
 if line.startswith(b'M ') and 'memo' not in changes:
  q=line.split(); changes['memo']=(line,b' '.join(q[:2]+[b'4294967294',q[3]])+b'\n')
 if line.startswith(b'H ') and 'memo hit' not in changes:
  q=line.split(); changes['memo hit']=(line,b' '.join(q[:2]+[b'4294967294',q[3]])+b'\n')
 if line.startswith(b'B ') and 'parent' not in changes:
  q=line.split(); changes['parent']=(line,b' '.join(q[:2]+[b'4294967294']+q[3:])+b'\n')
for label,(old,new) in changes.items():
 assert old in raw,label
 with tempfile.TemporaryDirectory() as d:
  path=Path(d)/'tampered.trace';path.write_bytes(raw.replace(old,new,1))
  r=subprocess.run([sys.executable,str(root/'validate.py'),str(path)],capture_output=True)
  assert r.returncode!=0,label
  print(label,'REJECTED')
