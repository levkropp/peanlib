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
(K+'inductive.rs','fn check_duplicated_univ_params<','duplicateGuard / duplicate_universe_exact'),
(K+'inductive.rs','fn names_one_of<','namesOneOf / name_occurs_exact / walk_initial'),
(K+'inductive.rs','fn has_ind_occ<','namesOneOf wrapper'),
(K+'inductive.rs','fn check_uniform_ind_occs<','uniformPrefixGuard / uniform_prefix_exact / uniform_prefix_no_underflow; full offset traversal and past pruning open'),
(K+'inductive.rs','fn is_valid_ind_app_idx<','sourceAppGuard / source_app_guard_exact'),
(K+'inductive.rs','fn is_valid_ind_app<','mutualAppGuard / mutual_app_exact'),
(K+'inductive.rs','fn is_rec_argument<','recursive argument head traversal pending'),
(K+'inductive.rs','fn check_positivity<','checkPos / check_positivity_sound; typed whnf + local freshness contracts unproved'),
(K+'inductive.rs','fn check_constructors<','walkConstructor/constructor_sound with pinned level model, typed oracle/source correspondence unproved'),
(K+'inductive.rs','fn check_inductive_types<','caller boundary, parameter/indices/mutual universe validation unproved'),
(K+'inductive.rs','fn declare_constructors<','environment registration boundary'),
(K+'inductive.rs','fn check_no_mvar_no_fvar<','M43/M44 metadata model, actual readback open'),
(K+'inductive.rs','fn check_name<','environment name freshness lookup boundary'),
(K+'inductive.rs','fn add_inductive<','whole inductive caller/nested elimination boundary unproved'),
(K+'inductive.rs','fn elim_only_at_universe_zero<','elimOnlyZero / unrestricted_elimination_shape / singleton_field_recovery; actual opened field data source binding unproved'),
(K+'inductive.rs','fn init_k_target<','kTarget / k_target_sound; actual source identity and field/type premise unproved'),
(K+'inductive.rs','fn mk_rec_rules<','mkRecRule / exact recursive_app_spine/rule_body_spine and generated_rule_lambda_count/closed; typed generation and native identity unproved'),
(K+'inductive.rs','fn declare_recursors<','recursor declaration boundary unproved'),
(K+'inductive.rs','fn check_recursors<','actual rule_preserves_type composition local model proved; full typing and native source tie open'),
('engines/slean-kernel/src/walk.rs','fn next<T: Terms>(&mut self','walk / skip_inv / expand_inv, structural identity; actual arena ID and iterator state/source tie open'),
('engines/slean-kernel/src/walk.rs','fn find<T: Terms>','walk / walk_initial'),
('engines/slean-kernel/src/expr.rs','fn instantiate_from<T: TermsMut>','openLocal / open_preserves_names for fresh free variable substitution, actual cached replace/lift/readback open'),
('engines/slean-kernel/src/expr.rs','fn instantiate1<T: TermsMut>','openLocal wrapper'),
(T+'terms.rs','fn app_spine(&self, mut e','sourceSpine / scan_buffer_refines / collect_outer_refines / source_spine_exact'),
('engines/slean-kernel/src/expr.rs','fn instantiate_rev<T: TermsMut>','instantiateLocals / instantiate_locals_occurrence / instantiate_locals_fvars for crossed locals, concrete cached replacement unproved'),
('engines/slean-kernel/src/level.rs','fn level_equiv(&mut self','upstream levelEquiv_right / mutual_result_level_sound; memory/executable correspondence unproved'),
('engines/slean-kernel/src/level.rs','fn level_geq(&mut self','upstream levelGeq_right / universe_guard_sound; memory/executable correspondence unproved'),
('engines/slean-kernel/src/level.rs','fn level_geq_core(&mut self','upstream levelGeqCore_right; memory/executable correspondence unproved'),
('engines/slean-kernel/src/level.rs','fn normalizes_to_zero(&self','upstream normalizesToZero_right / universe_guard_sound; memory/executable correspondence unproved'),
(K+'block.rs','fn check(&mut self, e: ExprId','actual whole constructor type oracle, unproved'),
(K+'block.rs','fn is_def_eq(&mut self, a: ExprId','actual conversion oracle, unproved'),
(K+'block.rs','fn ensure_type(&mut self, e: ExprId','actual field sort oracle, unproved'),
(K+'block.rs','fn mk_local_decl(&mut self','actual fresh local oracle, unproved'),
('engines/slean-kernel/src/expr.rs','fn abstract_fvars<T: TermsMut>','abstractLocals / instantiate_abstract_inverse, source rposition and reverse index; concrete replace/cache unproved'),
('engines/slean-kernel/src/expr.rs','fn abstract_fvars_with<T: TermsMut>','abstract_scoped / abstract_removes_fvars; actual offset overflow and memory unproved'),
(K+'block.rs','fn mk_binding(&mut self, fvars:','mkBinding / mk_binding_closed for non-let local binders; actual local lookup and source translation unproved'),
(K+'block.rs','fn mk_pi(&mut self, fvars:','mkBinding false wrapper'),
(K+'block.rs','fn mk_lambda(&mut self, fvars:','mkBinding true wrapper'),
(K+'block.rs','fn rule_preserves_type(&mut self','rulePreservesType / rule_check_type_preservation; actual semantic oracle contracts unproved'),
(K+'inductive.rs','fn rec_lparams(&self)','recLParams / rec_level_nodup, fresh generation separate'),
(K+'inductive.rs','fn init_elim_level<','elim-only decision proved; fresh parameter-name search separate'),
(K+'inductive.rs','fn ctor_fields<','recursor field extraction/cache boundary unproved'),
(K+'inductive.rs','fn rec_field<','recursive field extraction/typing boundary unproved'),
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
    upstream={}
    for n in ['Model','Value','Order','Size','Geq','Right']:
        f='proofs/kernel-levels/KernelLevels/'+n+'.lean'
        original=read(f).encode()
        local=Path(__file__).with_name('KernelLevels')/(n+'.lean')
        if local.read_bytes()!=original: raise ValueError('upstream proof differs: '+n)
        upstream[n]=sha(original)
    return {'revision':PIN,'files':{f:sha(b) for f,b in files.items()},'functions':ranges,'upstream_proofs':upstream}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('repo',type=Path);p.add_argument('--create',action='store_true');a=p.parse_args()
    data=compute(a.repo.resolve()); manifest=Path(__file__).with_name('SourceTie.json')
    if a.create:
        if manifest.exists(): raise ValueError('refusing overwrite immutable manifest')
        manifest.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    else:
        assert data==json.loads(manifest.read_text()),'source identity or extraction mismatch'
    print('exact pin,',len(data['files']),'whole file hashes,',len(data['functions']),'whole function spans PASS')
