#!/usr/bin/env python3
import sys,hashlib,json,subprocess
from pathlib import Path
r=Path(__file__).resolve().parent
m=json.loads((r/'TheoryManifest.json').read_text())
for key,path in [('lean4lean',sys.argv[1]),('batteries',sys.argv[2])]:
    repo=Path(path).resolve()
    assert subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD']).decode().strip()==m[key]['pin']
    for f,sha in m[key]['sha256'].items():
        b=subprocess.check_output(['git','-C',str(repo),'show',m[key]['pin']+':'+f])
        assert b==(repo/f).read_bytes()==(r/'TheorySources'/key/f).read_bytes()
        assert hashlib.sha256(b).hexdigest()==sha
    print(key,'exact source and license',len(m[key]['sha256']),'files PASS')
