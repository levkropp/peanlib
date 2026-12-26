from pathlib import Path
import sys,shutil
root=Path(sys.argv[1]);fixture=Path(sys.argv[2]);d=root/"engines/slean-kernel/src/nbe"
def edit(name,f):
 p=d/name;s=p.read_text(encoding="utf-8");v=f(s);assert v!=s,name;p.write_text(v,encoding="utf-8")
def once(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b,1)
def trace(s):
 old='if t!=vt || a.roots.len()!=2 || a.roots[0].mode!="T" || a.roots[0].l!=t || a.roots[1].mode!="T" ||a.roots[1].out!=Some(vt){return Err("unsupported final comparison; need exact identical native inferred and authorized type".into())}'
 new='if a.roots.len()!=if t==vt{2}else{3} || a.roots[0].mode!="T" || a.roots[0].l!=t || a.roots[1].mode!="T" ||a.roots[1].out!=Some(vt){return Err("missing exact final T root frames".into())}if t!=vt && !(a.roots[2].mode=="E" && a.roots[2].l==vt && a.roots[2].r==t && a.roots[2].out==Some(1)){return Err("missing exact final E success".into())}'
 s=once(s,old,new)
 s=once(s,"  self.m23_value(l);self.m23_value(r);","  self.m30_val(l);self.m30_val(r);let scope=self.m30_ctx();")
 s=once(s,'a.rows.push(format!("B {id} {parent} {mode} {} {} {ctx}",l.0,r.0));','a.rows.push(format!("B {id} {parent} {mode} {} {} {ctx}",l.0,r.0));a.rows.push(format!("FC {id} {scope}"));')
 s=once(s," fn m30_val(&self,v:V){"," pub(super) fn m30_val(&self,v:V){")
 a=s.index(" pub(super) fn m30_val");i=s.index("   Tag::App=>",a)
 s=s[:i]+'''   Tag::PiTyped=>{
    self.m30_expr(ExprId(n.a));
    self.m30_val(V::of_field(n.b));self.m30_val(V::of_field(n.c));self.m30_val(V::of_field(n.d));
    add(format!("YT {} {} {} {} {}",v.0,n.a,if V::of_field(n.b).is_none(){"-".into()}else{n.b.to_string()},n.c,n.d));
   },
'''+s[i:]
 s+='''
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
 pub(super) fn m31_binder(&self,kind:&str,e:ExprId,d:V,x:V){
  if !active(){return}
  self.m30_val(d);self.m30_val(x);let scope=self.m30_ctx();
  let id=CAP.with(|q|*q.borrow().as_ref().unwrap().stack.last().unwrap());
  add(format!("BD {id} {kind} {} {} {} {scope}",e.0,d.0,x.0));
 }
 pub(super) fn m31_eqbinder(&self,d:V,s:V,x:V){
  if !active(){return}
  self.m30_val(d);self.m30_val(s);self.m30_val(x);let scope=self.m30_ctx();
  let id=CAP.with(|q|*q.borrow().as_ref().unwrap().stack.last().unwrap());
  add(format!("EB {id} {} {} {} {scope}",d.0,s.0,x.0));
 }
 pub(super) fn m31_header(&self,n:NameId,e:ExprId,v:V,t:V){
  if !active(){return}
  self.m23_name(n);self.m30_val(v);self.m30_val(t);
  add(format!("HF {} {} {} {}",n.0,e.0,v.0,t.0));
 }
 pub(super) fn m31_value(&self,n:NameId,e:ExprId,ve:ExprId,t:V,v:V,vt:V){
  if !active(){return}
  self.m23_name(n);self.m30_val(t);self.m30_val(v);self.m30_val(vt);
  add(format!("VF {} {} {} {} {} {}",n.0,e.0,ve.0,t.0,v.0,vt.0));
 }
}
'''
 return s
edit("trace23.rs",trace)
edit("check.rs",lambda s:once(s,"if let Ok(t)=out.as_ref(){self.m23_value(*t);}","if let Ok(t)=out.as_ref(){self.m30_val(*t);}"))
def bind(s):
 s=once(s,"let x = self.open_binder_var(e, d);\n            chain.push((e, x, d));","let x = self.open_binder_var(e, d);\n            self.m31_binder(\"lam\",e,d,x);\n            chain.push((e, x, d));")
 s=once(s,"let x = self.open_binder_var(e, d);\n                        vars.push(x);","let x = self.open_binder_var(e, d);\n                        self.m31_binder(\"pi\",e,d,x);\n                        vars.push(x);")
 return s
edit("bind.rs",bind)
edit("conv.rs",lambda s:once(s,"            let more = self.under_next(&mut t, x, kind)?;","            self.m31_eqbinder(dt,ds,x);\n            let more = self.under_next(&mut t, x, kind)?;"))
def decl(s):
 s=once(s,"let s = self.check_v(tv)?;\n        match self.ensure_sort(s)?","let s = self.check_v(tv)?;\n        self.m31_header(cv.name,cv.ty,tv,s);\n        match self.ensure_sort(s)?")
 s=once(s,"super::trace23::root(cv.ty,value,t,vt);","self.m31_value(cv.name,cv.ty,value,t,v,vt);\n        super::trace23::root(cv.ty,value,t,vt);")
 return s
edit("decl.rs",decl)
ex=root/"engines/slean-kernel/examples"
shutil.copyfile(fixture,ex/"m31_probe.ndjson")
s=(ex/"m23_trace_worker.rs").read_text(encoding="utf-8")
s=once(s,'if this.stock.len()!=155','if this.stock.len()!=3')
s=once(s,'session.partition_direct_target_only(candidate)?','session.partition(candidate,include_bytes!("m31_probe.ndjson"),&[NamePart::Str("M31Probe".into()),NamePart::Str("dependent".into())])?')
s=once(s,'assert_eq!(registered.len(),156);','assert_eq!(registered.len(),4);')
s=s.replace("156 entries","4 entries")
(ex/"m31_probe_worker.rs").write_text(s,encoding="utf-8")
print("M31 source typing/binder/final frame hooks; exact independently stock-authenticated synthetic target and 3-declaration stock group")