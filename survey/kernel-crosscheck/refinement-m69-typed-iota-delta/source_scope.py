#!/usr/bin/env python3
import hashlib,sys,json,subprocess,re,ast
from pathlib import Path
pin='a4a914958b8daf0f66f02625f6a7455b61d6ac00'
src=Path(sys.argv[1]).resolve()
root=Path(__file__).resolve().parent
m=json.loads((root/'ScopeManifest.json').read_text())
assert subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD']).decode().strip()==pin
def h(b):return hashlib.sha256(b).hexdigest()
for name,x in m.items():
    file='engines/'+x['file']
    b=subprocess.check_output(['git','-C',str(src),'show',pin+':'+file])
    assert b==(src/file).read_bytes() and h(b)==x['source_sha256']
    exact=b[x['start']:x['end']]
    assert h(exact)==x['sha256']
    module='ExactScope' if name in ['undefRust','checkRust','beginRust','mixRust'] else 'ExactCachePolicy'
    s=re.search(r'^def '+name+r' : List Nat := (\[[^\n]*\])$',(root/(module+'.lean')).read_text(),re.M)
    assert s and bytes(ast.literal_eval(s[1]))==exact
grammar=json.loads((root/'ScopeGrammar.json').read_text())
sl=(root/'Scope.lean').read_text()
for n,g in grammar.items():
    s=re.search(r'^  \| \.'+n+r' => (\[[^\n]*\])$',sl,re.M)
    assert s and bytes(ast.literal_eval(s[1]))==g.encode()
assert len(m)==9
print('exact pinned 9 Rust scope/cache source spans plus independent grammar bytes PASS')
