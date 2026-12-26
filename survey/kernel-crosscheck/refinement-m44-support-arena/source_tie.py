#!/usr/bin/env python3
"""Strict source identities and explicit Rust→Lean metadata mapping inventory.
Not a Rust compiler or a formal source translation.
"""
import argparse, hashlib, json, re, subprocess
from pathlib import Path
PIN="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
T='engines/slean-term/src/'
K='engines/slean-kernel/src/nbe/'
SPECS=[
(T+'node.rs','pub fn build(\n        v: LevelView','levelBits / level_bits_sound'),
(T+'node.rs','fn lbr_under(k: u32)','nativeUnder / covers_under'),
(T+'node.rs','fn support_under(x: u32)','nativeSupportUnder (support semantic proof pending)'),
(T+'node.rs','fn wider(&self, o: &ExprNode)','nativeWider / nativeWider_correct'),
(T+'node.rs','fn support_for_parent(&self)','nativeSupportForParent (support semantic proof pending)'),
(T+'node.rs','fn make(\n        kind: ExprKind','nativeMake / wordMake / word_make_refines'),
(T+'node.rs','fn level_flags_to_expr(f: u8)','levelExprFlags / level_feature'),
(T+'node.rs','fn loose_bvar_range(&self)','nativeRange / wordRange / word_range_refines'),
(T+'node.rs','fn support_mask(&self)','nativeSupportMask (support semantic proof pending)'),
(T+'node.rs','fn flags(&self)','nativeFlags / make_feature'),
(T+'node.rs','fn has_fvar(&self)','nativeHasFVar'),
(T+'node.rs','fn has_mvar(&self) -> bool {\n        self.flags()','nativeHasMVar'),
(T+'node.rs','fn has_expr_mvar(&self)','nativeHasExprMVar'),
(T+'node.rs','fn has_level_mvar(&self)','nativeHasLevelMVar'),
(T+'node.rs','fn has_level_param(&self)','nativeHasLevelParam'),
(T+'node.rs','fn has_own_fvar(&self)','nativeHasOwnFVar'),
(T+'node.rs','fn build(v: ExprView','build dispatch'),
(T+'node.rs','fn build_other(v: ExprView','build cases, metadata projection'),
(T+'node.rs','fn build_binder(\n','build Lam/Pi'),
(T+'node.rs','fn build_app(f: ExprId','build App'),
(T+'terms.rs','fn levels_hash_flags_with(','levelListBits / level_list_bits_sound; iterator consumption premise'),
(K+'decl.rs','fn check_closed(&self','checkerClosed / check_closed_sound; valid non-NONE read premise'),
(T+'bulk.rs','fn build_other<const READY: bool>','source loader boundary, not verified'),
(T+'bulk.rs','fn kids_of(raw: &ExprNode','source loader boundary, not verified'),
(T+'mapped.rs','fn validate(&self)','mapped store boundary, not verified'),
(K+'eval.rs','fn reads_binder_quickly(','quickBinder / quick_binder_exact (node mask/range 0/1 only)'),
(K+'eval.rs','fn eval_node(','closed reset / exact key observation; actual evaluator not verified'),
(K+'eval.rs','fn read(&self, env: EnvId','unread guard, actual native environment read not verified'),
(K+'mod.rs','fn support_node(','fastSupport / fast_support_exact; slow support branch pending'),
(K+'mod.rs','fn support_slow(','support cache source identity, not verified'),
(K+'mod.rs','fn support_by_parts(','recursive 64-bit branch, not verified yet'),
(K+'mod.rs','fn closure_env(','closure environment readback/open flag, not verified'),
(K+'mod.rs','fn trim_node(','fast_trim_preserves_reads for abstract slots, actual frame/cache pending'),
(K+'mod.rs','fn trim_wide(','wide set sparse cache, not verified'),
(T+'bulk.rs','fn build_ids_with<const READY: bool>','Sparse.lean checked predecessor/fresh slot abstract model; parallel source correspondence pending'),
]
def sha(b): return hashlib.sha256(b).hexdigest()
def run(repo,*args): return subprocess.check_output(['git','-C',str(repo),*args])
def function(data,anchor):
    start=data.index(anchor)
    if data.count(anchor)!=1: raise ValueError(f'ambiguous anchor {anchor!r}')
    # Pinned exact Rust input; comments/strings are retained in source spans.
    # Braces inside format strings in these functions are balanced too.
    j=data.index('{',start)
    n=1; end=j+1
    while n:
        if data[end]=='{': n+=1
        elif data[end]=='}': n-=1
        end+=1
    return data[start:end],1+data[:start].count('\n'),1+data[:end].count('\n')
def compute(repo):
    if run(repo,'rev-parse','HEAD').decode().strip()!=PIN: raise ValueError('wrong pinned commit')
    files={}
    def read(f):
        if f not in files:
            b=run(repo,'show',PIN+':'+f)
            if (repo/f).read_bytes()!=b: raise ValueError('working source differs: '+f)
            files[f]=b
        return files[f].decode()
    ranges={}
    for f,anchor,meaning in SPECS:
        body,a,b=function(read(f),anchor)
        ranges[f'{f}:{a}-{b}']={'sha256':sha(body.encode()),'mapping':meaning,'rust':body}
    src=read(T+'node.rs')
    # Parse numeric and unsigned max constants, not values chosen from model.
    C=['LEVEL_HAS_PARAM','LEVEL_HAS_MVAR','HAS_FVAR','HAS_EXPR_MVAR','HAS_LEVEL_MVAR','HAS_LEVEL_PARAM','HAS_OWN_FVAR','BITS_EXTRA','LBR_LARGE','LARGE_RANGE','SUPPORT_MAX_RANGE','SUPPORT_NONE']
    constants={}
    for c in C:
        rhs=re.search(r'const '+c+r':\s*u(?:8|16|32)\s*=\s*([^;]+);',src).group(1)
        if re.fullmatch(r'[0-9]+',rhs): v=int(rhs)
        elif re.fullmatch(r'1 << [0-9]+',rhs): v=1<<int(rhs.split()[-1])
        elif rhs in ('u16::MAX','u32::MAX'): v=(1<<int(rhs[1:3]))-1
        else: raise ValueError(rhs)
        constants[c]=v
    assert constants=={'LEVEL_HAS_PARAM':1,'LEVEL_HAS_MVAR':2,'HAS_FVAR':1,'HAS_EXPR_MVAR':2,'HAS_LEVEL_MVAR':4,'HAS_LEVEL_PARAM':8,'HAS_OWN_FVAR':32,'BITS_EXTRA':16,'LBR_LARGE':65535,'LARGE_RANGE':2147483648,'SUPPORT_MAX_RANGE':31,'SUPPORT_NONE':4294967295}
    return {'revision':PIN,'files':{f:sha(b) for f,b in files.items()},'constants':constants,'functions':ranges}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('repo',type=Path);p.add_argument('--create',action='store_true');a=p.parse_args()
    data=compute(a.repo.resolve()); manifest=Path(__file__).with_name('SourceTie.json')
    if a.create:
        if manifest.exists(): raise ValueError('refusing overwrite immutable manifest')
        manifest.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    else:
        assert data==json.loads(manifest.read_text()),'source identity or extraction mismatch'
    print('exact pin,',len(data['files']),'whole file hashes,',len(data['constants']),'parsed constants,',len(data['functions']),'whole function spans PASS')
