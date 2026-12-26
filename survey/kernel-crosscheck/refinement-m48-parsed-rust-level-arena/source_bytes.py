#!/usr/bin/env python3
"""Extract two actual Rust functions from pinned source and bind exact bytes
to the formal byte parser. Parser and semantics live in stock Lean, not Python."""
import argparse,hashlib,json,subprocess
from pathlib import Path
PIN='a4a914958b8daf0f66f02625f6a7455b61d6ac00'
F='engines/slean-kernel/src/level.rs'
N='engines/slean-term/src/node.rs'
ROOT=Path(__file__).resolve().parent
def sha(x): return hashlib.sha256(x).hexdigest()
def git(repo,*args): return subprocess.check_output(['git','-C',str(repo),*args])
def read(repo,f):
    v=git(repo,'show',PIN+':'+f)
    if (repo/f).read_bytes()!=v: raise ValueError('modified source: '+f)
    return v
def extract(src,anchor):
    if src.count(anchor)!=1: raise ValueError('nonunique anchor')
    i=src.index(anchor);j=src.index(b'{',i);n=1;k=j+1
    while n:
        if src[k]==123:n+=1
        elif src[k]==125:n-=1
        k+=1
    return i,k,src[i:k]
def compute(repo):
    if git(repo,'rev-parse','HEAD').decode().strip()!=PIN: raise ValueError('wrong pin')
    src=read(repo,F);node=read(repo,N)
    text='namespace ExactSource\n'
    functions={}
    for name,label in [('is_not_zero','isNotZeroRust'),('normalizes_to_zero','normalizesToZeroRust')]:
        a,b,data=extract(src,('fn '+name+'(').encode())
        text+=f'def {label} : List Nat := '+str(list(data))+'\n'
        functions[name]={'file':F,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
    text+='end ExactSource\n'
    boundaries={}
    for label,anchor in [('LevelNode.view',b'pub fn view(&self) -> LevelView'),('LevelNode.build',b'pub fn build(\n        v: LevelView')]:
        a,b,data=extract(node,anchor)
        boundaries[label]={'file':N,'byte_start':a,'byte_end_exclusive':b,'sha256':sha(data),'rust':data.decode(),'proof_boundary':'actual memory/readback/publication correspondence still unproved'}
    upstream={}
    for n in ['Model','Value','Order','Size','Geq','Right']:
        f='proofs/kernel-levels/KernelLevels/'+n+'.lean'
        data=read(repo,f)
        if (ROOT/'KernelLevels'/(n+'.lean')).read_bytes()!=data: raise ValueError('upstream proof changed: '+n)
        upstream[f]=sha(data)
    manifest={'pin':PIN,'source_files':{F:sha(src),N:sha(node)},'functions':functions,
              'boundary_functions':boundaries,'upstream_proofs':upstream,'generated_lean_sha256':sha(text.encode())}
    return text,manifest
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('--create',action='store_true');a=p.parse_args()
    text,manifest=compute(a.source.resolve());mp=ROOT/'SourceManifest.json'
    assert (ROOT/'ExactSource.lean').read_bytes()==text.encode(),'actual Rust extraction / formal Lean bytes differ'
    if a.create:
        if mp.exists(): raise ValueError('immutable source manifest exists')
        mp.write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    else:
        assert manifest==json.loads(mp.read_text()),'source manifest mismatch'
    print('exact pin, 2 actual source byte spans -> exact formal Lean byte lists, 2 source files, 2 native readback boundary spans, 6 upstream source proof files PASS')
