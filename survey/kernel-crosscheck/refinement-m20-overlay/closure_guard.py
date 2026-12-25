from pathlib import Path
p=Path("engines/slean-kernel/src/nbe/mod.rs");s=p.read_text("utf-8-sig")
anchor="    pub(super) fn closure_env(&mut self, env: EnvId, e: ExprId, n: &ExprNode) -> R<(EnvId, bool)> {"
assert s.count(anchor)==1
b=s.index("{",s.index(anchor));j=b+1;d=1
while d:d+=int(s[j]=="{")-int(s[j]=="}");j+=1
orig=s[b+1:j-1]
post="""
        })();
        // M20 fixed direct lane: semantic support theorem + independent
        // frozen metadata audit authorize use of the exact base mask. Any
        // dynamically constructed closure or wide mask is outside this narrow
        // source proof boundary and fails closed instead of being assumed.
        if self.loading.is_some_and(|l|l.loader().research_exact_value_keys()) {
            if let Ok((kept,open))=checked {
                assert!(e.0 & LOCAL_BIT == 0,"dynamic closure term outside fixed authority");
                let mask=n.support_mask().expect("exact frozen closure mask required");
                let range=n.loose_bvar_range();
                assert!(range<32,"wide closure outside fixed authority");
                let mut actual_open=false;
                for i in 0..range {
                    if (mask>>i)&1!=0 {
                        let before=self.research_env_get_slow(env,i);
                        let after=self.research_env_get_slow(kept,i);
                        assert_eq!(before,after,"closure trimmed a read variable");
                        if let Some(v)=before { actual_open |= self.open(v); }
                        else { actual_open=true; }
                        research_readback(6);
                    }
                }
                assert_eq!(open,actual_open,"closure free-variable flag mismatch");
                research_readback(5);
            }
        }
        checked
    """
s=s[:b+1]+"\n        let checked=(||{"+orig+post+s[j-1:]
s=s.replace("RESEARCH_READBACK: [std::sync::atomic::AtomicUsize;5]","RESEARCH_READBACK: [std::sync::atomic::AtomicUsize;7]").replace("[const {std::sync::atomic::AtomicUsize::new(0)};5]","[const {std::sync::atomic::AtomicUsize::new(0)};7]").replace("pub fn research_readback_counts() -> [usize;5]","pub fn research_readback_counts() -> [usize;7]")
p.write_text(s,"utf8")

