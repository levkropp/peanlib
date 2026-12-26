#!/usr/bin/env python3
import sys,subprocess,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
pin='6ae4dd2312b907ffe8de495662e8b874eacc4c66'
b=subprocess.check_output(['git','-C',str(repo),'show',pin+':survey/kernel-crosscheck/refinement-m7/Dependent.lean'])
assert b==(root/'Dependent.lean').read_bytes()
assert hashlib.sha256(b).hexdigest()=='79a4223b971179f096ada1f025a1eec0951580e85c570da613a3efc8cc8212e0'
print('exact independent archived M7 structural typing checker source PASS')
