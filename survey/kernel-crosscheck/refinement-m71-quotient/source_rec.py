#!/usr/bin/env python3
import hashlib,sys,json,subprocess,re,ast
from pathlib import Path
pin='a4a914958b8daf0f66f02625f6a7455b61d6ac00'
src=Path(sys.argv[1]).resolve();root=Path(__file__).resolve().parent
m=json.loads((root/'RecManifest.json').read_text())
assert subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD']).decode().strip()==pin
def h(b):return hashlib.sha256(b).hexdigest()
for name,x in m.items():
    file=x['file']
    b=subprocess.check_output(['git','-C',str(src),'show',pin+':'+file])
    assert b==(src/file).read_bytes() and h(b)==x['source_sha256']
    exact=b[x['start']:x['end']]
    assert h(exact)==x['sha256']
    found=re.search(r'^def '+name+r' : List Nat := (\[[^\n]*\])$',(root/'ExactRec.lean').read_text(),re.M)
    assert found and bytes(ast.literal_eval(found[1]))==exact
s=(root/'RecGrammar.txt').read_text();ms=list(re.finditer(r'^(\w+Rust)$',s,re.M))
for i,mx in enumerate(ms):
    key=mx[1];g=s[mx.end():ms[i+1].start() if i+1<len(ms) else len(s)].strip().encode()
    found=re.search(r'^def '+key+r' : List Nat := (\[[^\n]*\])$',(root/'RecGrammar.lean').read_text(),re.M)
    assert found and bytes(ast.literal_eval(found[1]))==g
assert len(m)==9 and len(ms)==9 and set(m)=={x[1] for x in ms}
assert m['infosARust']['end']==m['infosB1Rust']['start'] and m['infosB1Rust']['end']==m['infosB2Rust']['start']
print('9 exact pinned Rust recursor generation source spans (all recognized) PASS')
