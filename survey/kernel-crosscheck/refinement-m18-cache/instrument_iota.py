from pathlib import Path
p=Path("engines/slean-kernel/src/nbe/whnf.rs");s=p.read_text("utf-8-sig")
start=s.index("fn reduce_ind_rec(");end=s.index("\n    /// The position of",start);prefix=s[:start];body=s[start:end];suffix=s[end:]
old="        major = mw?;";assert body.count(old)==1
body=body.replace(old,old+"\n        let major_before_eta = major;")
old="        // A `Nat` literal's constructor";assert body.count(old)==1
body=body.replace(old,"        let eta_changed = major != major_before_eta;\n        let was_string = self.tag(major) == Tag::Str;\n"+old)
anchor="        Ok(Some(self.mk_apps(rhs, &all)))";assert body.count(anchor)==1
diag="""        // M18 research observation only: reconstruct exact argument vector and
        // report concrete ordinary-iota branch metadata, never change verdict.
        static IOTA_TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *IOTA_TRACE.get_or_init(|| std::env::var_os("SLEAN_RESEARCH_IOTA_TRACE").is_some()) {
            let ctor_arity = match self.decl_any(ctor) {
                Some(ConstantInfo::Ctor(c)) => Some(c.num_params + c.num_fields),
                _ => None,
            };
            let ctor_fields = match self.decl_any(ctor) {
                Some(ConstantInfo::Ctor(c)) => Some(c.num_fields),
                _ => None,
            };
            let first = r.first_index_idx();
            let mut expected: Vec<V> = args[..first].iter().copied().collect();
            let literal = match lit {
                Some(None) => "zero",
                Some(Some(p)) => { if rule.nfields == 1 { expected.push(p); } "succ" },
                None => {
                    let margs=self.args(major);
                    expected.extend(margs.iter().skip(margs.len()-rule.nfields as usize).copied());
                    "none"
                }
            };
            expected.extend(args.iter().skip(major_idx+1).copied());
            let agrees=expected.as_slice()==&all[..];
            let raw=self.ex(rule.rhs);
            eprintln!("IOTA\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                self.st.name_to_string(r.cval.name),self.st.name_to_string(ctor),
                r.k,eta_changed,literal,was_string,first,major_idx,nargs,args.len(),rule.nfields,k,
                ctor_arity.map_or(-1,|n|n as i64),ctor_fields.map_or(-1,|n|n as i64),
                self.st.levels(ls).len(),r.cval.level_params.len(),raw.is_closed(),
                raw.kind()==ExprKind::Lam,all.len());
            eprintln!("IOTAARGS\t{agrees}");
        }
"""
body=body.replace(anchor,diag+anchor)
p.write_text(prefix+body+suffix,"utf-8")

