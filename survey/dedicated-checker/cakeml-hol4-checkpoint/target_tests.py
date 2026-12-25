from pathlib import Path
import subprocess,hashlib,json
root=Path(__file__).parent
fixture=root/'../m14-slean-bench/source/candidate.stream'
raw=fixture.read_bytes()
rows=raw.decode().splitlines();assert rows[0]=='M12-CONSTRUCTOR-1 9956' and rows[-2:] == ['T 167','P 9955']
nodes=rows[1:-2]
def add(node):nodes.append(node);return len(nodes)-1
hyp=add('C 19');intro=add('C 21');ident=add(f'A {intro} {hyp}');app=add('C 22');f=add(f'A {app} 167');f=add(f'A {f} {ident}');proof=add(f'A {f} 9955')
variant=('M12-CONSTRUCTOR-1 '+str(len(nodes))+'\n'+'\n'.join(nodes)+f'\nT 167\nP {proof}\n').encode()
small=b'M12-CONSTRUCTOR-1 9\nC 1\nC 6\nA 1 0\nA 2 0\nC 11\nA 4 0\nC 20\nA 6 5\nC 18\nT 3\nP 7\n'
cases=[('exact target original proof',raw,True,True),('exact target distinct proof',variant,True,True),('valid different target',small,True,False),('wrong proof',raw.replace(b'P 9955\n',b'P 0\n'),False,False),('malformed no LF',raw[:-1],False,False),('wrong target root',raw.replace(b'T 167\n',b'T 0\n'),False,False)]
report=[]
for label,blob,e1,e2 in cases:
 vals=[]
 for exe,expected in [('checker.cake',e1),('checker-bound.cake',e2)]:
  r=subprocess.run([root/'cake-x64'/exe],input=blob,stdout=subprocess.PIPE,stderr=subprocess.PIPE);assert r.returncode==0 and r.stdout==(b'ACCEPT\n' if expected else b'REJECT\n'),(label,exe,r.stdout,r.stderr);vals.append(r.stdout.decode().strip())
 report.append({'case':label,'sha256':hashlib.sha256(blob).hexdigest(),'unbound':vals[0],'bound':vals[1]})
(root/'target-tests.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
