from pathlib import Path
import sys
w,p=map(Path,sys.argv[1:3])
d=w/"engines/slean-kernel/src/nbe"
def once(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b,1)
f=d/"whnf.rs";s=f.read_text(encoding="utf-8")
s=once(s,"Ok(Some(self.mk_apps(rhs, &all)))","""let out = self.mk_apps(rhs, &all);
        self.m33_iota(v,args[major_idx],major,r.cval.name,ctor,ri,rule.rhs,rhs,out,ls,
            r.num_params,r.num_motives,r.num_minors,r.num_indices,rule.nfields,r.k,eta_changed,was_string,
            match lit {Some(None)=>"zero",Some(Some(_))=>"succ",None=>"none"}, &args,&all);
        Ok(Some(out))""")
f.write_text(s,encoding="utf-8")
f=d/"trace23.rs";s=f.read_text(encoding="utf-8")
s+='''
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
 #[allow(clippy::too_many_arguments)]
 pub(super) fn m33_iota(&self,before:V,raw_major:V,major:V,rec:NameId,ctor:NameId,ri:usize,raw_rhs:ExprId,rhs:V,out:V,ls:LevelsId,
   np:u32,nm:u32,nmn:u32,ni:u32,nf:u32,k:bool,eta:bool,string:bool,literal:&str,args:&[V],all:&[V]){
   if !active(){return}
   for v in [before,raw_major,major,rhs,out].into_iter().chain(args.iter().copied()).chain(all.iter().copied()){self.m30_val(v)}
   self.m30_expr(raw_rhs);self.m23_name(rec);self.m23_name(ctor);
   let id=CAP.with(|q|q.borrow().as_ref().unwrap().stack.last().copied().unwrap_or(0));
   let ctx=self.m30_ctx();let lv=csv29(self.st.levels(ls).iter().map(|l|l.0));
   let av=csv29(args.iter().map(|v|v.0));let bv=csv29(all.iter().map(|v|v.0));
   add(format!("IR {id} {ctx} {} {} {} {} {} {ri} {} {} {} {np} {nm} {nmn} {ni} {nf} {} {} {} {literal} {lv} {av} {bv}",before.0,raw_major.0,major.0,rec.0,ctor.0,raw_rhs.0,rhs.0,out.0,usize::from(k),usize::from(eta),usize::from(string)));
 }
}
'''
f.write_text(s,encoding="utf-8")
ex=w/"engines/slean-kernel/examples"
s=(ex/"m32_probe_worker.rs").read_text(encoding="utf-8")
s=once(s,'this.stock.len()!=8','this.stock.len()!=7')
s=s.replace("m32_probe.ndjson","m33_probe.ndjson").replace('"M32Probe"','"M33Probe"').replace('"deltaUnit"','"natOrdinary"')
s=once(s,'registered.len(),9','registered.len(),8').replace('9 entries','8 entries')
(ex/"m33_probe_worker.rs").write_text(s,encoding="utf-8")
(ex/"m33_probe.ndjson").write_bytes((p/"Probe.ndjson").read_bytes())
