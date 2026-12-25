from pathlib import Path
import re,sys
b=Path(sys.argv[1])
def edit(f,fn):
 p=b/f
 s=p.read_text(encoding='utf8')
 old=s
 s=fn(s)
 assert s!=old
 p.write_text(s,encoding='utf8')
def replace1(s,old,new):
 assert s.count(old)==1,(old,s.count(old))
 return s.replace(old,new)
def wrap(s,name,signature,mode,lhs,rhs,ret):
 old=signature+' {'
 implsig=signature.replace('fn '+name+'(', 'fn '+name+'_m23(').replace('pub(super) ', '')
 args={'check_v':'v','check_arg_v':'a,d','def_eq':'t,s','def_eq_core_in':'t,s,missed'}[name]
 return replace1(s,old,signature+' {\n        let id=self.m23_begin("'+mode+'",'+lhs+','+rhs+');\n        let out=self.'+name+'_m23('+args+');\n        super::trace23::finish(id, '+ret+');\n        out\n    }\n    '+implsig+' {')
def conv(s):
 s=wrap(s,'def_eq','pub(super) fn def_eq(&mut self, t: V, s: V) -> R<bool>','E','t','s','out.as_ref().ok().map(|x|u32::from(*x))')
 s=wrap(s,'def_eq_core_in','fn def_eq_core_in(&mut self, t: V, s: V, missed: bool) -> R<bool>','C','t','s','out.as_ref().ok().map(|x|u32::from(*x))')
 s=replace1(s,'if kt == ks {\n            return Ok(true);','if kt == ks {\n            super::trace23::mark("key",kt,ks);\n            return Ok(true);')
 s=replace1(s,'if t == s {\n            return Ok(true);','if t == s {\n            super::trace23::mark("id",t,s);\n            return Ok(true);')
 s=replace1(s,'if self.equal_before(kt, ks) {\n            return Ok(true);','if self.equal_before(kt, ks) {\n            super::trace23::memo("H",kt,ks);\n            return Ok(true);')
 s=replace1(s,'self.deq_memo.insert(pair(kt, ks), ());','self.deq_memo.insert(pair(kt, ks), ());\n            super::trace23::memo("M",kt,ks);')
 s=replace1(s,'if kt == ks || self.equal_before(kt, ks) {\n            return Ok(Some(true));','if kt == ks {\n            super::trace23::mark("quick-key",kt,ks);\n            return Ok(Some(true));\n        }\n        if self.equal_before(kt,ks) {\n            super::trace23::memo("H",kt,ks);\n            return Ok(Some(true));')
 # actual core terminating branch tags, each at exact Rust return site
 for old,new in [
 ('if let Some(r) = q {\n            return Ok(r);','if let Some(r) = q {\n            super::trace23::mark("quick",t,s);\n            return Ok(r);'),
 ('if self.is_const0(w, self.names.bool_true) {\n                return Ok(true);','if self.is_const0(w, self.names.bool_true) {\n                super::trace23::mark("bool-true",w,s);\n                return Ok(true);'),
 ('if let Some(r) = self.def_eq_unreduced(t, s)? {\n            return Ok(r);','if let Some(r) = self.def_eq_unreduced(t, s)? {\n            super::trace23::mark("unreduced",t,s);\n            return Ok(r);'),
 ('&& let Some(r) = self.quick(t_n, s_n)?\n        {\n            return Ok(r);','&& let Some(r) = self.quick(t_n, s_n)?\n        {\n            super::trace23::mark("quick-reduced",t_n,s_n);\n            return Ok(r);'),
 ('if let Some(r) = self.def_eq_reduced(t_n, s_n)? {\n            return Ok(r);','if let Some(r) = self.def_eq_reduced(t_n, s_n)? {\n            super::trace23::mark("proof-irrel",t_n,s_n);\n            return Ok(r);'),
 ('if let Some(r) = self.lazy_delta(&mut t_n, &mut s_n)? {\n            return Ok(r);','if let Some(r) = self.lazy_delta(&mut t_n, &mut s_n)? {\n            super::trace23::mark("lazy",t_n,s_n);\n            return Ok(r);'),
 ('&& self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))\n        {\n            return Ok(true);','&& self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))\n        {\n            super::trace23::mark("constant",t_n,s_n);\n            return Ok(true);'),
 ('if nt.tag == Tag::FVar && ns.tag == Tag::FVar && nt.a == ns.a {\n            return Ok(true);','if nt.tag == Tag::FVar && ns.tag == Tag::FVar && nt.a == ns.a {\n            super::trace23::mark("local",t_n,s_n);\n            return Ok(true);'),
 ('return self.def_eq_core(t_nn, s_nn);','super::trace23::mark("reduce",t_nn,s_nn);\n            return self.def_eq_core(t_nn, s_nn);'),
 ('if self.def_eq_app(t_n, s_n)? {\n            return Ok(true);','if self.def_eq_app(t_n, s_n)? {\n            super::trace23::mark("app",t_n,s_n);\n            return Ok(true);'),
 ('if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {\n            return Ok(true);','if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {\n            super::trace23::mark("eta",t_n,s_n);\n            return Ok(true);'),
 ('if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {\n            return Ok(true);','if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {\n            super::trace23::mark("eta-struct",t_n,s_n);\n            return Ok(true);'),
 ('self.unit_like(t_n, s_n)\n    }','super::trace23::mark("unit-like",t_n,s_n);\n        self.unit_like(t_n, s_n)\n    }')
 ]: s=replace1(s,old,new)
 s=replace1(s,'&& self.lazy_delta_proj(V::of_field(nt.c), V::of_field(ns.c), NameId(nt.a), nt.b)?\n        {\n            return Ok(true);','&& self.lazy_delta_proj(V::of_field(nt.c), V::of_field(ns.c), NameId(nt.a), nt.b)?\n        {\n            super::trace23::mark("proj",t_n,s_n);\n            return Ok(true);')
 # strings disallowed (actual witness no strings); explicit unsupported successful branch rejects in trace validation.
 for a,z in [('t_n','s_n'),('s_n','t_n')]:
  s=replace1(s,f'if let Some(r) = self.string_lit_expansion({a}, {z})? {{\n            return Ok(r);',f'if let Some(r) = self.string_lit_expansion({a}, {z})? {{\n            super::trace23::mark("string",{a},{z});\n            return Ok(r);')
 return s
edit('conv.rs',conv)
def checks(s):
 s=wrap(s,'check_v','pub(super) fn check_v(&mut self, v: V) -> R<V>','T','v','V::NONE','out.as_ref().ok().map(|x|x.0)')
 s=wrap(s,'check_arg_v','fn check_arg_v(&mut self, a: V, d: V) -> R<bool>','A','a','d','out.as_ref().ok().map(|x|u32::from(*x))')
 s=replace1(s,'Some(t) => Ok(t),\n            None => self.check_v_miss(v, k),','Some(t) => {super::trace23::mark("type-cache",k,t);Ok(t)},\n            None => self.check_v_miss(v, k),')
 s=replace1(s,'let t = self.check_node(v)?;','let t = self.check_node(v)?;\n        super::trace23::mark("type-node",v,t);')
 s=replace1(s,'(mm.checked_ty, mm.checked) = (t, tag);','(mm.checked_ty, mm.checked) = (t, tag);\n                super::trace23::mark("type-insert",k,t);')
 s=replace1(s,'let at = self.check_v(a)?;\n        // Equal values','let at = self.check_v(a)?;\n        super::trace23::arg(a,at,d);\n        // Equal values')
 return s
edit('check.rs',checks)
def decl(s):
 return replace1(s,'if vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))? {','super::trace23::root(cv.ty,value,t,vt);\n        if vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))? {')
edit('decl.rs',decl)
def mod(s):
 return s+'\nmod trace23;\npub use trace23::{begin_trace as m23_begin_trace, finish_trace as m23_finish_trace};\n'
edit('mod.rs',mod)
