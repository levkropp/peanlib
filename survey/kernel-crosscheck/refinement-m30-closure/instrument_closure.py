from pathlib import Path
import sys
d=Path(sys.argv[1])/"engines/slean-kernel/src/nbe"
t=d/"trace23.rs"
s=t.read_text(encoding="utf-8")
assert "struct Capture30" not in s
s=s.replace("pub fn begin_trace(){E29.with", "pub fn begin_trace(){C30.with(|q|*q.borrow_mut()=Capture30::default());E29.with",1)
s=s.replace('if E29.with(|e|!e.borrow().stack.is_empty())','if C30.with(|q|!q.borrow().eval.is_empty()||!q.borrow().inst.is_empty())||E29.with(|e|!e.borrow().stack.is_empty())',1)
s+='''
#[derive(Default)]
struct Capture30{
 next:usize,eval:Vec<usize>,inst:Vec<usize>,exprs:HashSet<u32>,envs:HashSet<u32>,vals:HashSet<u32>,
 ctxs:HashMap<Vec<u32>,usize>,eval_total:usize,inst_total:usize
}
thread_local!{static C30:RefCell<Capture30>=RefCell::new(Capture30::default());}
pub(super) fn m30_eval_mark(kind:&str){
 if !active(){return}
 let id=C30.with(|q|q.borrow().eval.last().copied().unwrap_or(0));
 if id!=0{add(format!("YK {id} {kind}"))}
}
pub(super) fn m30_inst_mark(kind:&str){
 if !active(){return}
 let id=C30.with(|q|q.borrow().inst.last().copied().unwrap_or(0));
 if id!=0{add(format!("IK {id} {kind}"))}
}
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
 fn m30_ctx(&self)->usize{
  let ids=self.lctx.opened().iter().map(|v|v.0).collect::<Vec<_>>();
  let (id,fresh)=C30.with(|q|{let mut q=q.borrow_mut();if let Some(&id)=q.ctxs.get(&ids){(id,false)}else{let id=q.ctxs.len();q.ctxs.insert(ids.clone(),id);(id,true)}});
  if fresh{
   for &v in self.lctx.opened(){self.m30_val(v)}
   add(format!("YC {id} {}",csv29(ids.iter().copied())));
  }
  id
 }
 fn m30_expr(&self,e:ExprId){
  if !C30.with(|q|q.borrow_mut().exprs.insert(e.0)){return}
  let n=self.ex(e);let cl=u8::from(n.is_closed());let k=n.loose_bvar_range();
  use slean_term::Shape;
  match n.shape(){
   Shape::BVar(i)=>add(format!("YX {} {cl} {k} bvar {i}",e.0)),
   Shape::Sort(l)=>{self.m23_level(l);add(format!("YX {} {cl} {k} sort {}",e.0,l.0))},
   Shape::Const(c,ls)=>{self.m23_name(c);let ls=self.st.levels(ls);for &l in ls{self.m23_level(l)};add(format!("YX {} {cl} {k} const {} {}",e.0,c.0,csv29(ls.iter().map(|l|l.0))))},
   Shape::NatSmall(x)=>add(format!("YX {} {cl} {k} nat {x}",e.0)),
   Shape::NatBig(x)=>add(format!("YX {} {cl} {k} nat {}",e.0,self.st.nat(x))),
   Shape::App(f,a)=>{self.m30_expr(f);self.m30_expr(a);add(format!("YX {} {cl} {k} app {} {}",e.0,f.0,a.0))},
   Shape::Lam(t,b)=>{self.m30_expr(t);self.m30_expr(b);add(format!("YX {} {cl} {k} lam {} {}",e.0,t.0,b.0))},
   Shape::Pi(t,b)=>{self.m30_expr(t);self.m30_expr(b);add(format!("YX {} {cl} {k} pi {} {}",e.0,t.0,b.0))},
   _=>add(format!("YX {} {cl} {k} unsupported {:?}",e.0,n.kind()))
  }
 }
 fn m30_slot_csv(&self,xs:&[V])->String{
  if xs.is_empty(){return "-".into()}
  xs.iter().map(|v|{assert!(!v.is_none());if *v==self.w.unread{"u".into()}else{v.0.to_string()}}).collect::<Vec<_>>().join(",")
 }
 fn m30_env(&self,e:EnvId){
  if !C30.with(|q|q.borrow_mut().envs.insert(e.0)){return}
  let n=self.envs[e.0 as usize];
  let vals=(0..n.len).map(|k|self.env_get(e,k).expect("raw env_get read")).collect::<Vec<_>>();
  for &v in &vals{if v!=self.w.unread{self.m30_val(v)}}
  add(format!("YO {} {} {}",e.0,n.len,self.m30_slot_csv(&vals)));
  if n.len==0{add(format!("YE {} empty",e.0));return}
  if !n.frame{
   let mut pre=vec![n.head];
   pre.extend_from_slice(&n.run[..usize::from(n.depth)-1]);
   self.m30_env(n.base);
   add(format!("YE {} run {} {} {}",e.0,n.len,n.base.0,self.m30_slot_csv(&pre)));
  }else if n.sparse{
   let words=&self.wide_sets[n.base.0 as usize];
   let start=n.head.0 as usize;let own=&self.frame_vals[start..start+usize::from(n.depth)];
   let w=words.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(",");
   add(format!("YE {} sparse {} {} {}",e.0,n.len,if w.is_empty(){"-".into()}else{w},self.m30_slot_csv(own)));
  }else{
   let start=n.head.0 as usize;let own=&self.frame_vals[start..start+n.own() as usize];
   self.m30_env(n.tail);
   if n.tail==EnvId::EMPTY{
    add(format!("YE {} dense {} {} - - {}",e.0,n.len,n.tail.0,self.m30_slot_csv(own)));
   }else{
    let (sid,past)=n.skip();self.m30_env(sid);
    add(format!("YE {} dense {} {} {} {} {}",e.0,n.len,n.tail.0,sid.0,past,self.m30_slot_csv(own)));
   }
  }
 }
 fn m30_val(&self,v:V){
  if v.is_none()||v==self.w.unread||!C30.with(|q|q.borrow_mut().vals.insert(v.0)){return}
  self.m23_value(v);
  let n=self.node(v);
  match n.tag {
   Tag::Lam|Tag::Pi=>{
    self.m30_expr(ExprId(n.a));self.m30_env(EnvId::of_field(n.b));self.m29_sub(Sub(n.c));
    if n.tag==Tag::Pi{self.m30_val(V::of_field(n.d))}
    add(format!("YL {} {:?} {} {} {} {}",v.0,n.tag,n.a,n.b,n.c,if n.tag==Tag::Pi{n.d.to_string()}else{"-".into()}));
   },
   Tag::App=>{
    self.m30_val(V::of_field(n.a));
    let len=super::own_args(n.c) as usize;let start=n.b as usize;let own=&self.spine[start..start+len];
    let prev=if n.c>super::SPINE_PART{Some(self.spine[start-1])}else{None};
    if let Some(p)=prev{self.m30_val(p)}
    for &a in own{self.m30_val(a)}
    add(format!("YW {} {} {} {} {}",v.0,n.a,n.c,prev.map_or("-".into(),|x|x.0.to_string()),csv29(own.iter().map(|a|a.0))));
   },
   Tag::NatBig=>add(format!("YN {} {}",v.0,self.big(n.a))),
   _=>()
  }
 }
 pub(super) fn m30_begin(&self,e:ExprId,n:&slean_term::ExprNode,env:EnvId,sub:Sub)->usize{
  if !active(){return 0}
  use slean_term::Shape;
  let track=matches!(n.shape(),Shape::BVar(_)|Shape::Lam(..)|Shape::Pi(..));
  let id=C30.with(|q|{let mut q=q.borrow_mut();q.eval_total+=1;let id=if track{q.next+=1;q.next}else{0};q.eval.push(id);id});
  if id!=0{
   assert_eq!(*n,*self.ex(e));let env=if n.is_closed(){EnvId::EMPTY}else{env};
   self.m30_expr(e);self.m30_env(env);self.m29_sub(sub);let ctx=self.m30_ctx();
   add(format!("YB {id} {} {} {} {ctx}",e.0,env.0,sub.0));
  }
  id
 }
 pub(super) fn m30_end(&self,id:usize,out:Option<V>){
  if !active(){return}
  C30.with(|q|assert_eq!(q.borrow_mut().eval.pop(),Some(id)));
  if id!=0{
   if let Some(v)=out{self.m30_val(v)}
   let ctx=self.m30_ctx();add(format!("YD {id} {} {ctx}",out.map_or("-".into(),|v|v.0.to_string())));
  }
 }
 pub(super) fn m30_inst_begin(&self,c:V,x:V)->usize{
  if !active(){return 0}
  let n=self.node(c);let track=matches!(n.tag,Tag::Lam|Tag::Pi);
  let id=C30.with(|q|{let mut q=q.borrow_mut();q.inst_total+=1;let id=if track{q.next+=1;q.next}else{0};q.inst.push(id);id});
  if id!=0{self.m30_val(c);self.m30_val(x);let ctx=self.m30_ctx();add(format!("IB {id} {} {} {ctx}",c.0,x.0));}
  id
 }
 pub(super) fn m30_push_env(&self,e:EnvId){
  if !active(){return}
  let id=C30.with(|q|q.borrow().inst.last().copied().unwrap_or(0));
  if id!=0{self.m30_env(e);add(format!("IP {id} {}",e.0));}
 }
 pub(super) fn m30_inst_end(&self,id:usize,out:Option<V>){
  if !active(){return}
  C30.with(|q|assert_eq!(q.borrow_mut().inst.pop(),Some(id)));
  if id!=0{if let Some(v)=out{self.m30_val(v)}let ctx=self.m30_ctx();add(format!("ID {id} {} {ctx}",out.map_or("-".into(),|v|v.0.to_string())));}
 }
}
'''
t.write_text(s,encoding="utf-8")
q=d/"eval.rs"; s=q.read_text(encoding="utf-8")
s=s.replace("let id=self.m29_begin(e,n,env,sub);","let id=self.m30_begin(e,n,env,sub);",1).replace("self.m29_end(id,r.as_ref().ok().copied());","self.m30_end(id,r.as_ref().ok().copied());",1).replace("super::trace23::m29_mark(","super::trace23::m30_eval_mark(")
needle="    pub(super) fn inst(&mut self, clo: V, x: V) -> R<V> {"
assert s.count(needle)==1
s=s.replace(needle,needle+'''
        let id=self.m30_inst_begin(clo,x);
        let r=self.inst_m30_inner(clo,x);
        self.m30_inst_end(id,r.as_ref().ok().copied());
        r
    }
    fn inst_m30_inner(&mut self, clo: V, x: V) -> R<V> {''')
i=s.index("    fn inst_m30_inner"); j=s.index("    /// The domain",i)
b=s[i:j]
assert b.count("return Ok(V::of_field(c.2));")==1
b=b.replace("return Ok(V::of_field(c.2));",'super::trace23::m30_inst_mark("cache");return Ok(V::of_field(c.2));')
assert b.count("let mut b = super::bind::Bound::default();")==1
b=b.replace("let mut b = super::bind::Bound::default();",'super::trace23::m30_inst_mark("typed");let mut b = super::bind::Bound::default();')
assert b.count("let env = self.push(EnvId::of_field(n.b), x)?;")==1
b=b.replace("let env = self.push(EnvId::of_field(n.b), x)?;",'super::trace23::m30_inst_mark("ordinary");let env = self.push(EnvId::of_field(n.b), x)?;self.m30_push_env(env);')
s=s[:i]+b+s[j:]
q.write_text(s,encoding="utf-8")
print("actual ordinary closure eval/BVar/inst hooks, independent raw run/dense/sparse environment descriptors and exact logical env_get observations")