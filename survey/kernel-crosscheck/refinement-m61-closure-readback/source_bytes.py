#!/usr/bin/env python3
"""Exact Rust source byte extraction and metadata constants.
The actual grammar and operational interpretation are proved in Lean."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
PIN='a4a914958b8daf0f66f02625f6a7455b61d6ac00'
NODE='engines/slean-term/src/node.rs'
DECL='engines/slean-kernel/src/nbe/decl.rs'
ERROR='engines/slean-kernel/src/error.rs'
BULK='engines/slean-term/src/bulk.rs'
IDS='engines/slean-term/src/ids.rs'
TERMS='engines/slean-term/src/terms.rs'
HASH='engines/slean-term/src/hash.rs'
ROOT=Path(__file__).resolve().parent
def sha(x): return hashlib.sha256(x).hexdigest()
def git(repo,*args): return subprocess.check_output(['git','-C',str(repo),*args])
def extract(src,anchor):
    if src.count(anchor)!=1: raise ValueError('nonunique anchor '+str(anchor))
    i=src.index(anchor);j=src.index(b'{',i);n=1;k=j+1
    while n:
        if src[k]==123:n+=1
        elif src[k]==125:n-=1
        k+=1
    return i,k,src[i:k]
def compute(repo):
    if git(repo,'rev-parse','HEAD').decode().strip()!=PIN: raise ValueError('wrong pin')
    files={}
    for f in [NODE,DECL,ERROR,BULK,IDS,TERMS,HASH]:
        b=git(repo,'show',PIN+':'+f)
        if (repo/f).read_bytes()!=b: raise ValueError('working source modified: '+f)
        files[f]=b
    functions={}
    exact={}
    specs={NODE:[(b'fn make(\n        kind: ExprKind','makeRust'),(b'fn loose_bvar_range(&self)','rangeRust'),(b'fn flags(&self)','flagsRust'),(b'fn has_fvar(&self)','hasFvarRust'),(b'fn has_mvar(&self) -> bool {\n        self.flags()','hasMvarRust')],
           DECL:[(b'fn check_closed(','checkRust')]}
    for f,fs in specs.items():
        ns='ExactWords' if f==NODE else 'ExactClosed'
        t='namespace '+ns+'\n'
        for anchor,label in fs:
            a,b,data=extract(files[f],anchor)
            t+=f'def {label} : List Nat := '+str(list(data))+'\n'
            functions[label]={'file':f,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
        t+='end '+ns+'\n'
        assert (ROOT/(ns+'.lean')).read_bytes()==t.encode(),'actual source / Lean byte mismatch'
        exact[ns+'.lean']=sha(t.encode())
    t='namespace ExactBuild\n'
    for anchor,label in [(b'fn wider(&self, o: &ExprNode)','widerRust'),(b'fn support_for_parent(&self)','parentRust'),
        (b'fn lbr_under(k: u32)','underRust'),(b'fn support_under(x: u32)','supUnderRust'),
        (b'fn build_app(f: ExprId','appRust'),(b'fn build_binder(\n','binderRust')]:
        a,b,data=extract(files[NODE],anchor)
        t+=f'def {label} : List Nat := '+str(list(data))+'\n'
        functions[label]={'file':NODE,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
    t+='end ExactBuild\n'
    assert (ROOT/'ExactBuild.lean').read_bytes()==t.encode(),'actual builder source / Lean byte mismatch'
    exact['ExactBuild.lean']=sha(t.encode())
    # Exact contiguous full function coverage: branch chunks include all
    # whitespace, punctuation, and final match/function braces, no gaps.
    start,end,full=extract(files[NODE],b'fn build_other(v: ExprView')
    anchors=[('bvar',b'ExprView::BVar(i)'),('fvar',b'ExprView::FVar(f)'),('mvar',b'ExprView::MVar(m)'),('sort',b'ExprView::Sort(l)'),('const',b'ExprView::Const(c, ls)'),('app',b'ExprView::App(f, a)'),('lam',b'ExprView::Lam(x, t, b, bi)'),('pi',b'ExprView::Pi(x, t, b, bi)'),('let',b'ExprView::Let(x, t, val, b, nondep)'),('natSmall',b'ExprView::Nat(crate::NatValue::Small(v))'),('natBig',b'ExprView::Nat(crate::NatValue::Big(id))'),('str',b'ExprView::Str(s)'),('mdata',b'ExprView::MData(m, e)'),('proj',b'ExprView::Proj(s, i, e)')]
    ps=[full.index(a) for _,a in anchors]+[len(full)]
    chunks=[('prefix',start,start+ps[0],full[:ps[0]])]+[(name,start+ps[i],start+ps[i+1],full[ps[i]:ps[i+1]]) for i,(name,_) in enumerate(anchors)]
    assert b''.join(c[3] for c in chunks)==full
    a,b,data=extract(files[NODE],b'fn level_flags_to_expr(f: u8)')
    chunks.append(('levelFlags',a,b,data))
    t='namespace ExactOther\n'
    for name,a,b,data in chunks:
        t+=f'def {name}Rust : List Nat := '+str(list(data))+'\n'
        functions[name+'Rust']={'file':NODE,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
    t+='end ExactOther\n'
    assert (ROOT/'ExactOther.lean').read_bytes()==t.encode(),'actual complete branch fragments / Lean bytes differ'
    exact['ExactOther.lean']=sha(t.encode())
    a,b,data=extract(files[NODE],b'fn build(v: ExprView')
    t='namespace ExactDispatch\ndef buildRust : List Nat := '+str(list(data))+'\nend ExactDispatch\n'
    assert (ROOT/'ExactDispatch.lean').read_bytes()==t.encode(),'actual dispatcher bytes differ'
    exact['ExactDispatch.lean']=sha(t.encode())
    functions['dispatchRust']={'file':NODE,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
    assert re.search(rb'const FOREIGN_FVAR: u32 = 1 << 31;',files[IDS])
    lstart,lend,lfull=extract(files[NODE],b'pub fn build(\n        v: LevelView')
    lanc=[('zero',b'LevelView::Zero =>'),('succ',b'LevelView::Succ(l) =>'),('max',b'LevelView::Max(x, y) =>'),('imax',b'LevelView::IMax(x, y) =>'),('param',b'LevelView::Param(n) =>'),('mvar',b'LevelView::MVar(n) =>')]
    lps=[lfull.index(a) for _,a in lanc]+[len(lfull)]
    lchunks=[('prefix',NODE,lstart,lstart+lps[0],lfull[:lps[0]])]+[(name,NODE,lstart+lps[i],lstart+lps[i+1],lfull[lps[i]:lps[i+1]]) for i,(name,_) in enumerate(lanc)]
    assert b''.join(c[4] for c in lchunks)==lfull
    for name,f,anchor in [('zeroConst',NODE,b'const ZERO: LevelNode'),('listCall',TERMS,b'fn levels_hash_flags<T: Terms + ?Sized>'),('listFlags',TERMS,b'fn levels_hash_flags_with('),('listHash',HASH,b'fn list_hash(')]:
        a,b,data=extract(files[f],anchor)
        if name=='zeroConst' and files[f][b:b+1]==b';': b+=1;data=files[f][a:b]
        lchunks.append((name,f,a,b,data))
    t='namespace ExactLevelFlags\n'
    for name,f,a,b,data in lchunks:
        t+=f'def {name}Rust : List Nat := '+str(list(data))+'\n'
        functions['levelFlag_'+name+'Rust']={'file':f,'byte_start':a,'byte_end_exclusive':b,'bytes':len(data),'sha256':sha(data),'rust':data.decode()}
    t+='end ExactLevelFlags\n'
    assert (ROOT/'ExactLevelFlags.lean').read_bytes()==t.encode(),'actual level/list source byte mismatch'
    exact['ExactLevelFlags.lean']=sha(t.encode())
    upstream={}
    for name in ['Model','Value','Order','Size','Geq','Right']:
        f='proofs/kernel-levels/KernelLevels/'+name+'.lean'
        b=git(repo,'show',PIN+':'+f)
        if (ROOT/'KernelLevels'/(name+'.lean')).read_bytes()!=b: raise ValueError('upstream proof bytes mismatch '+name)
        upstream[f]=sha(b)
    constants={}
    C=['LEVEL_HAS_PARAM','LEVEL_HAS_MVAR','HAS_FVAR','HAS_EXPR_MVAR','HAS_LEVEL_MVAR','HAS_LEVEL_PARAM','HAS_OWN_FVAR','BITS_EXTRA','LBR_LARGE','LARGE_RANGE','SUPPORT_MAX_RANGE','SUPPORT_NONE']
    for c in C:
        rhs=re.search(r'const '+c+r':\s*u(?:8|16|32)\s*=\s*([^;]+);',files[NODE].decode()).group(1)
        if re.fullmatch(r'[0-9]+',rhs): v=int(rhs)
        elif re.fullmatch(r'1 << [0-9]+',rhs): v=1<<int(rhs.split()[-1])
        elif rhs in ('u16::MAX','u32::MAX'): v=(1<<int(rhs[1:3]))-1
        else: raise ValueError(rhs)
        constants[c]=v
    assert constants=={'LEVEL_HAS_PARAM':1,'LEVEL_HAS_MVAR':2,'HAS_FVAR':1,'HAS_EXPR_MVAR':2,'HAS_LEVEL_MVAR':4,'HAS_LEVEL_PARAM':8,'HAS_OWN_FVAR':32,'BITS_EXTRA':16,'LBR_LARGE':65535,'LARGE_RANGE':2147483648,'SUPPORT_MAX_RANGE':31,'SUPPORT_NONE':4294967295}
    constants['FOREIGN_FVAR']=1<<31
    boundary={}
    for f,anchor,label in [(ERROR,b'fn reject<T>','reject'),(ERROR,b'fn reject_as<T>','reject_as'),
        (NODE,b'fn build_other(v: ExprView','ExprNode.build_other'),(NODE,b'fn build_binder(\n','ExprNode.build_binder'),
        (NODE,b'fn build_app(f: ExprId','ExprNode.build_app'),(BULK,b'fn build_ids_with<const READY: bool>','bulk.build_ids_with'),
        (BULK,b'fn kids_of(raw: &ExprNode','bulk.kids_of')]:
        a,b,data=extract(files[f],anchor)
        boundary[label]={'file':f,'byte_start':a,'byte_end_exclusive':b,'sha256':sha(data),'rust':data.decode()}
    for key in ['reject','reject_as']:
        assert 'Err(Box::new(' in boundary[key]['rust']
    return {'pin':PIN,'source_files':{f:sha(b) for f,b in files.items()},'functions':functions,'constants':constants,
            'boundary_functions_reviewed_not_parsed':boundary,'generated_lean_sha256':exact,'upstream_proofs':upstream,'level_build_complete_bytes':{'sha256':sha(lfull),'start':lstart,'end_exclusive':lend,'bytes':len(lfull)},'build_other_complete_bytes':{'sha256':sha(full),'start':start,'end_exclusive':end,'bytes':len(full)}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('--create',action='store_true');a=p.parse_args()
    manifest=compute(a.source.resolve());mp=ROOT/'SourceManifest.json'
    if a.create:
        if mp.exists(): raise ValueError('immutable manifest already exists')
        mp.write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    else:
        assert manifest==json.loads(mp.read_text()),'source identity mismatch'
    print('exact pin, 40 actual Rust byte spans -> 6 formal Lean byte-list files, complete build_other and LevelNode.build contiguous chunks, 7 full source file hashes, 13 parsed constants, 6 exact upstream proof modules, 7 reviewed boundary spans PASS')
