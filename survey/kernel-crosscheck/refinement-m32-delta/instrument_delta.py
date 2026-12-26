from pathlib import Path
import sys
w,p=map(Path,sys.argv[1:3])
d=w/"engines/slean-kernel/src/nbe"
def replace(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b)
# M31 worktree is an isolated research checkout, with packet immutable.
f=d/"conv.rs";s=f.read_text(encoding="utf-8")
s=replace(s,'Some(u) => super::dbg_scope!(self, "lazy-unfold", self.whnf_core_cheap(u)),','''Some(u) => {
                let q = super::dbg_scope!(self, "lazy-unfold", self.whnf_core_cheap(u))?;
                self.m32_unfold(v,u,q,d.name());
                Ok(q)
            },''')
s=replace(s,'let ts = self.type_of(s)?;\n        self.def_eq_core(t_type, ts)','''let ts = self.type_of(s)?;
        let ok = self.def_eq_core(t_type, ts)?;
        self.m32_unit(t,s,tt,t_type,ts,i,ok);
        Ok(ok)''')
f.write_text(s,encoding="utf-8")
f=d/"trace23.rs";s=f.read_text(encoding="utf-8")
s+='''
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
 pub(super) fn m32_unfold(&self,from:V,unfold:V,to:V,n:NameId){
  if !active(){return}
  self.m30_val(from);self.m30_val(unfold);self.m30_val(to);self.m23_name(n);
  let id=CAP.with(|q|*q.borrow().as_ref().unwrap().stack.last().unwrap());
  let ctx=self.m30_ctx();
  add(format!("DU {id} {} {} {} {} {ctx}",from.0,unfold.0,to.0,n.0));
 }
 pub(super) fn m32_unit(&self,t:V,s:V,tt:V,wh:V,ts:V,n:NameId,ok:bool){
  if !active(){return}
  self.m30_val(t);self.m30_val(s);self.m30_val(tt);self.m30_val(wh);self.m30_val(ts);self.m23_name(n);
  let id=CAP.with(|q|*q.borrow().as_ref().unwrap().stack.last().unwrap());
  let ctx=self.m30_ctx();
  add(format!("UU {id} {} {} {} {} {} {} {} {ctx}",t.0,s.0,tt.0,wh.0,ts.0,n.0,usize::from(ok)));
 }
}
'''
f.write_text(s,encoding="utf-8")
ex=w/"engines/slean-kernel/examples"
s=(ex/"m31_probe_worker.rs").read_text(encoding="utf-8")
s=replace(s,'this.stock.len()!=3','this.stock.len()!=8')
s=s.replace("m31_probe.ndjson","m32_probe.ndjson").replace('"M31Probe"','"M32Probe"').replace('"dependent"','"deltaUnit"')
s=replace(s,'registered.len(),4','registered.len(),9').replace('4 entries','9 entries')
(ex/"m32_probe_worker.rs").write_text(s,encoding="utf-8")
(ex/"m32_probe.ndjson").write_bytes((p/"Probe.ndjson").read_bytes())
