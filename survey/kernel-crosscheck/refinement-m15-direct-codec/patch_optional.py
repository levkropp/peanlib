from pathlib import Path
p=Path("engines/slean-kernel/src/nbe/mod.rs")
s=p.read_text("utf-8-sig")
old="""            if self.ensure_const(c).is_ok()
                && let Some(ci) = self.decl_any(c)"""
new="""            if let Some(loading) = self.loading.filter(|_| L::LOADS) {
                loading.loader().research_optional_probe(Some(c));
            }
            let present = self.ensure_const(c).is_ok();
            if let Some(loading) = self.loading.filter(|_| L::LOADS) {
                loading.loader().research_optional_probe(None);
            }
            if present
                && let Some(ci) = self.decl_any(c)"""
assert s.count(old)==1
p.write_text(s.replace(old,new),"utf-8")
p=Path("engines/slean-kernel/examples/m16_fixed_loader.rs");s=p.read_text("utf-8-sig")
s=s.replace("absent_target: Cell<usize>,","absent_target: Cell<usize>,\n    probe: Cell<Option<NameId>>,\n    optional_absent: RefCell<HashSet<NameId>>,")
s=s.replace("fn load(&self,name:NameId,local:&mut Local<'_>)","fn research_optional_probe(&self, name:Option<NameId>){self.probe.set(name)}\n    fn load(&self,name:NameId,local:&mut Local<'_>)")
needle='let mut c=self.stock.get(&name).ok_or_else(||{eprintln!("missing authorized name {} ({name:?})",local.name_to_string(name));self.fail(name)})?.clone();'
assert s.count(needle)==1
s=s.replace(needle,"""if self.probe.get()==Some(name) && !self.stock.contains_key(&name) && name.0 >= (1u32 << 31) {
            self.optional_absent.borrow_mut().insert(name);
            return Ok(None);
        }
        """+needle)
s=s.replace("target_absence_checks={} denied={:?}","target_absence_checks={} optional_builtin_absent={} denied={:?}")
s=s.replace("l.absent_target.get(),*denied","l.absent_target.get(),l.optional_absent.borrow().len(),*denied")
p.write_text(s,"utf-8")

