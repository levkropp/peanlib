"""Verify pinned native source bytes and exact spans, not executable soundness."""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
m=json.loads(pathlib.Path(__file__).with_name('SourcePins.json').read_text())
assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()==m['commit']
b=(root/m['file']).read_bytes()
assert hashlib.sha256(b).hexdigest()==m['sha256']
ls=b.splitlines(keepends=True)
for s in m['spans']:
    assert hashlib.sha256(b''.join(ls[s['startLine']-1:s['endLine']])).hexdigest()==s['sha256']
    print(s['name'],s['sha256'],'PASS')
