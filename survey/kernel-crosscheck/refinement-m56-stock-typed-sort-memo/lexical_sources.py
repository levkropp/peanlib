#!/usr/bin/env python3
"""Verify reused formal canonical JSON proof source exact archived Peanlib commit."""
import sys,hashlib,subprocess,json
from pathlib import Path
root=Path(__file__).resolve().parent;repo=Path(sys.argv[1]).resolve()
pin='6ae4dd2312b907ffe8de495662e8b874eacc4c66'
prefix='survey/kernel-crosscheck/refinement-m6b-lexical/'
hashes={}
for n in ['Bytes','Decimal','Tokens','Frame','Tree','Rows']:
    f=n+'.lean';b=subprocess.check_output(['git','-C',str(repo),'show',pin+':'+prefix+f])
    assert (root/f).read_bytes()==b,f+' differs from audited archived source'
    hashes[f]=hashlib.sha256(b).hexdigest()
m={'commit':pin,'prefix':prefix,'sha256':hashes}
if len(sys.argv)==3:
    path=root/'LexicalManifest.json'
    assert not path.exists()
    path.write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')
else:
    assert m==json.loads((root/'LexicalManifest.json').read_text())
print('six exact archived canonical JSON formal proof source modules PASS')
