from pathlib import Path
p=Path("engines/slean-kernel/src/nbe/eval.rs");s=p.read_text("utf-8-sig")
needle="pub(super) fn proj_field(&self, s: NameId, i: u32, x: V) -> Option<V> {";start=s.index(needle);b=s.index("{",start);j=b+1;d=1
while d:d+=int(s[j]=="{")-int(s[j]=="}");j+=1
orig=s[b+1:j-1]
post="""
        static TRACE:std::sync::OnceLock<bool>=std::sync::OnceLock::new();
        if *TRACE.get_or_init(||std::env::var_os("SLEAN_RESEARCH_PROJ_TRACE").is_some()) {
            let mut ctext=String::new();let (mut k,mut p,mut fields,mut match_ind)=(0u32,-1i64,-1i64,false);
            if let Some((c,_,a))=self.const_head(x) {
                ctext=self.st.name_to_string(c);k=a;
                if let Some(ConstantInfo::Ctor(cv))=self.decl_any(c) {
                    p=cv.num_params as i64;fields=cv.num_fields as i64;match_ind=cv.induct==s;
                }
            }
            eprintln!("PROJ_FIELD\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
               self.st.name_to_string(s),i,ctext,k,p,fields,match_ind,checked.is_some());
        }
        checked
    """
s=s[:b+1]+"\n        let checked=(||{"+orig+"})();"+post+s[j-1:];p.write_text(s,"utf8")
p=Path("engines/slean-kernel/src/nbe/infer.rs");s=p.read_text("utf-8-sig")
start=s.index("pub(super) fn proj_type(");b=s.index("{",start);j=b+1;d=1
while d:d+=int(s[j]=="{")-int(s[j]=="}");j+=1
orig=s[b+1:j-1]
orig=orig.replace("let nparams = i_val.num_params as usize;","let nparams = i_val.num_params as usize;\n        audit_params=nparams as i64;audit_indices=i_val.num_indices as i64;audit_ctors=i_val.ctors.len() as i64;audit_nargs=nargs as i64;")
orig=orig.replace("let is_prop_type = self.is_prop(ty)?;","let is_prop_type = self.is_prop(ty)?;audit_prop=is_prop_type;")
orig=orig.replace("if self.uses_arg(r) {","if self.uses_arg(r) {\n                audit_used+=1;")
orig=orig.replace("if is_prop_type && !self.is_prop(d)? {","if is_prop_type { audit_prop_checks+=1; if !self.is_prop(d)? {")
orig=orig.replace("return self.invalid_proj(v);\n                }\n                // As it is written","return self.invalid_proj(v);\n                }}\n                // As it is written")
orig=orig.replace("return self.invalid_proj(v);\n        }\n        Ok(d)","return self.invalid_proj(v);\n        }}\n        Ok(d)")
pre="""
        let audit_n=self.node(v);
        let (mut audit_params,mut audit_indices,mut audit_ctors,mut audit_nargs)=(-1i64,-1i64,-1i64,-1i64);
        let (mut audit_used,mut audit_prop_checks)=(0u32,0u32);
        let mut audit_prop=false;
        let checked=(||{
"""
post="""
        })();
        static TRACE:std::sync::OnceLock<bool>=std::sync::OnceLock::new();
        if *TRACE.get_or_init(||std::env::var_os("SLEAN_RESEARCH_PROJ_TRACE").is_some()) {
            eprintln!("PROJ_TYPE\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
               self.st.name_to_string(NameId(audit_n.a)),audit_n.b,audit_params,audit_indices,audit_ctors,audit_nargs,
               audit_used,audit_prop,audit_prop_checks,checked.is_ok());
        }
        checked
    """
s=s[:b+1]+pre+orig+post+s[j-1:];p.write_text(s,"utf8")
p=Path("engines/slean-kernel/src/nbe/whnf.rs");s=p.read_text("utf-8-sig")
start=s.index("pub(super) fn reduce_proj_core(");b=s.index("{",start);j=b+1;d=1
while d:d+=int(s[j]=="{")-int(s[j]=="}");j+=1
orig=s[b+1:j-1]
pre="\n        let initial_string=self.tag(x)==Tag::Str;\n        let checked=(||{"
post="""
        })();
        static TRACE:std::sync::OnceLock<bool>=std::sync::OnceLock::new();
        if *TRACE.get_or_init(||std::env::var_os("SLEAN_RESEARCH_PROJ_TRACE").is_some()) {
            eprintln!("PROJ_REDUCE\t{}\t{}\t{}\t{}",self.st.name_to_string(s),i,initial_string,checked.as_ref().is_ok_and(|x|x.is_some()));
        }
        checked
    """
s=s[:b+1]+pre+orig+post+s[j-1:];p.write_text(s,"utf8")
# Synthetic exact overlay object test exercises generated Expr cases not seen
# in fixed proof actual worker (its intern operations can be level/name only).
p=Path("engines/slean-kernel/examples/m20_exact_overlay.rs");s=p.read_text("utf-8-sig")
needle='    println!("mutated expected bytes rejected");';assert s.count(needle)==1
extra="""
    let mut local=Local::new(&plan.export().store);
    let a=local.mk_name_from_dotted("M20Research.synthetic.a");
    let b=local.mk_name_from_dotted("M20Research.synthetic.b");
    assert!(a.is_local()&&b.is_local()&&a!=b);
    let t=local.mk_sort(LevelId::ZERO);
    let x=local.mk_bvar(0);
    let la=local.mk_lam(a,t,x,BinderInfo::Default);
    let lb=local.mk_lam(b,t,x,BinderInfo::Default);
    assert!(la.is_local()&&lb.is_local()&&la!=lb);
    assert_eq!(local.mk_lam(a,t,x,BinderInfo::Default),la);
    let app=local.mk_app(la,lb);
    assert_eq!(local.expr_view(app),ExprView::App(la,lb));
    let prior=local.expr_view(la);
    for i in 0..1000u32 { let e=local.mk_bvar(i+1);assert_eq!(local.expr_view(e),ExprView::BVar(i+1)); }
    assert_eq!(local.expr_view(la),prior);
    local.clear_terms();
    let next=local.mk_lam(b,t,x,BinderInfo::Default);
    assert_eq!(local.expr_view(next),ExprView::Lam(b,t,x,BinderInfo::Default));
    println!("synthetic overlay distinct binder names, repeat identity, arena growth, clear/new readback passed");
"""
# After clear_terms the old t/x may be local, must regenerate their IDs.
extra=extra.replace("let next=local.mk_lam(b,t,x,BinderInfo::Default);","let t=local.mk_sort(LevelId::ZERO);let x=local.mk_bvar(0);\n    let next=local.mk_lam(b,t,x,BinderInfo::Default);")
s=s.replace(needle,needle+extra)
p.write_text(s,"utf8")

