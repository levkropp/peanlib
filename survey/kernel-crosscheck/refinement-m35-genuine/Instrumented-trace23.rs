use super::{Vk,value::*};
use crate::loader::EnvLoader;
use slean_term::{ExprId,NameId,LevelsId,LevelId,NameView,NameNumber,LevelView,Terms};
use std::{cell::RefCell,collections::{HashSet,HashMap}};
#[derive(Clone)]
struct Child{mode:String,l:u32,r:u32,out:Option<u32>}
struct Frame{mode:String,l:u32,r:u32,marks:Vec<(String,u32,u32)>,args:Option<(u32,u32,u32)>,memo:Vec<(u32,u32)>,hits:Vec<(u32,u32)>,children:Vec<Child>}
struct Capture {
 rows:Vec<String>, stack:Vec<usize>, modes:Vec<String>, n:usize, seen:HashSet<u32>,
 seen_names:HashSet<u32>, seen_levels:HashSet<u32>, success:HashSet<(u32,u32)>, type_success:HashMap<u32,u32>, failed:Option<String>, final_root:usize, frames:Vec<Frame>, roots:Vec<Child>, root_values:Option<(u32,u32)>
}
thread_local!{static CAP:RefCell<Option<Capture>>=const{RefCell::new(None)};}
pub fn begin_trace(){C30.with(|q|*q.borrow_mut()=Capture30::default());E29.with(|e|*e.borrow_mut()=Eval29::default());CAP.with(|c|{assert!(c.borrow().is_none());*c.borrow_mut()=Some(Capture{rows:vec![],stack:vec![],modes:vec![],n:0,seen:HashSet::new(),seen_names:HashSet::new(),seen_levels:HashSet::new(),success:HashSet::new(),type_success:HashMap::new(),failed:None,final_root:0,frames:vec![],roots:vec![],root_values:None})})}
pub fn finish_trace()->Result<Vec<String>,String>{if C30.with(|q|!q.borrow().eval.is_empty()||!q.borrow().inst.is_empty())||E29.with(|e|!e.borrow().stack.is_empty()){return Err("incomplete eval29 stack".into())};CAP.with(|c|{let a=c.borrow_mut().take().ok_or("trace disabled")?;if let Some(err)=a.failed{return Err(err)};if !a.stack.is_empty()||a.final_root!=1{return Err(format!("trace incomplete frames={} roots={}",a.stack.len(),a.final_root))};let (t,vt)=a.root_values.ok_or("missing expected/inferred")?;
if a.roots.len()!=if t==vt{2}else{3} || a.roots[0].mode!="T" || a.roots[0].l!=t || a.roots[1].mode!="T" ||a.roots[1].out!=Some(vt){return Err("missing exact final T root frames".into())}if t!=vt && !(a.roots[2].mode=="E" && a.roots[2].l==vt && a.roots[2].r==t && a.roots[2].out==Some(1)){return Err("missing exact final E success".into())}
Ok(a.rows)})}
fn add(s:String){CAP.with(|c|{if let Some(a)=c.borrow_mut().as_mut(){a.rows.push(s)}})}
fn active()->bool{CAP.with(|c|c.borrow().is_some())}
fn first(v:V)->bool{CAP.with(|c|c.borrow_mut().as_mut().is_some_and(|a|a.seen.insert(v.0)))}
fn bad(a:&mut Capture,s:String){if a.failed.is_none(){a.failed=Some(s)}}
pub(super) fn mark(rule:&str,l:V,r:V){CAP.with(|c|{if let Some(a)=c.borrow_mut().as_mut(){let id=*a.stack.last().expect("marker without frame");a.rows.push(format!("K {id} {rule} {} {}",l.0,r.0));a.frames.last_mut().unwrap().marks.push((rule.to_string(),l.0,r.0));match rule{"type-insert"=>{a.type_success.insert(l.0,r.0);},"type-cache"=>if a.type_success.get(&l.0)!=Some(&r.0){bad(a,format!("type memo lacks trace insert {l:?} {r:?}"))},_=>{}}}})}
pub(super) fn memo(kind:&str,l:V,r:V){CAP.with(|c|{if let Some(a)=c.borrow_mut().as_mut(){let id=*a.stack.last().expect("memo event without frame");let p=if l.0<=r.0{(l.0,r.0)}else{(r.0,l.0)};a.rows.push(format!("{kind} {id} {} {}",l.0,r.0));if kind=="M"{
let frame=a.frames.last_mut().unwrap();
if !frame.children.iter().any(|c|c.mode=="C"&&c.l==l.0&&c.r==r.0&&c.out==Some(1)){bad(a,format!("memo insert lacks prior exact successful core {p:?}"))}
else{a.frames.last_mut().unwrap().memo.push(p);a.success.insert(p);}
}else if !a.success.contains(&p){bad(a,format!("equality memo lacks trace insert {p:?}"))}else{a.frames.last_mut().unwrap().hits.push(p);}}})}
pub(super) fn arg(a:V,t:V,d:V){CAP.with(|c|{if let Some(s)=c.borrow_mut().as_mut(){let id=*s.stack.last().expect("argument event without frame");s.rows.push(format!("P {id} {} {} {}",a.0,t.0,d.0));let f=s.frames.last_mut().unwrap();if f.args.replace((a.0,t.0,d.0)).is_some(){bad(s,"duplicate argument event".into())}}})}
pub(super) fn root(t:ExprId,v:ExprId,expected:V,inferred:V){CAP.with(|c|{if let Some(a)=c.borrow_mut().as_mut(){a.final_root+=1;a.root_values=Some((expected.0,inferred.0));a.rows.push(format!("F {} {} {} {}",t.0,v.0,expected.0,inferred.0))}})}
pub(super) fn finish(id:usize,out:Option<u32>){if id==0{return};CAP.with(|c|{let mut c=c.borrow_mut();let a=c.as_mut().expect("trace dropped");assert_eq!(a.stack.pop(),Some(id));let mode=a.modes.pop().unwrap();a.rows.push(format!("D {id} {} {}",mode,out.map_or("-".to_string(),|x|x.to_string())));
let f=a.frames.pop().unwrap();
let child=Child{mode:f.mode.clone(),l:f.l,r:f.r,out};
if !validate_frame(&f,out){bad(a,format!("frame {id} {mode} structural premises failed"));}
if let Some(p)=a.frames.last_mut(){p.children.push(child)}else{a.roots.push(child)}})}
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
 fn m23_name(&self,id:NameId){
  let fresh=CAP.with(|c|c.borrow_mut().as_mut().is_some_and(|a|a.seen_names.insert(id.0)));
  if !fresh{return}
  match self.st.name_view(id){
   NameView::Anonymous=>add(format!("N {} anon",id.0)),
   NameView::Str(pre,s)=>{self.m23_name(pre);let h=self.st.str(s).as_bytes().iter().map(|x|format!("{x:02x}")).collect::<String>();add(format!("N {} str {} {}",id.0,pre.0,h))},
   NameView::Num(pre,NameNumber::Small(k))=>{self.m23_name(pre);add(format!("N {} num {} {}",id.0,pre.0,k))},
   NameView::Num(pre,NameNumber::Big(k))=>{self.m23_name(pre);add(format!("N {} num {} {}",id.0,pre.0,self.st.str(k)))}
  }
 }
 fn m23_level(&self,id:LevelId){
  let fresh=CAP.with(|c|c.borrow_mut().as_mut().is_some_and(|a|a.seen_levels.insert(id.0)));
  if !fresh{return}
  match self.st.level_view(id){
   LevelView::Zero=>add(format!("L {} zero",id.0)),
   LevelView::Succ(x)=>{self.m23_level(x);add(format!("L {} succ {}",id.0,x.0))},
   LevelView::Max(x,y)=>{self.m23_level(x);self.m23_level(y);add(format!("L {} max {} {}",id.0,x.0,y.0))},
   LevelView::IMax(x,y)=>{self.m23_level(x);self.m23_level(y);add(format!("L {} imax {} {}",id.0,x.0,y.0))},
   LevelView::Param(n)=>{self.m23_name(n);add(format!("L {} param {}",id.0,n.0))},LevelView::MVar(_)=>CAP.with(|c|{if let Some(a)=c.borrow_mut().as_mut(){bad(a,"universe metaprogram variable in trace".into())}}),
  }
 }
 pub(super) fn m23_value(&self,v:V){
  if v.is_none()||!first(v){return}
  let n=self.node(v);
  add(format!("V {} {:?} {} {} {} {} {} {}",v.0,n.tag,u8::from(n.open),u8::from(n.binds),n.a,n.b,n.c,n.d));
  match n.tag{
   Tag::App=>{self.m23_value(V::of_field(n.a));let args=self.args(v);add(format!("S {} {}",v.0,args.iter().map(|x|x.0.to_string()).collect::<Vec<_>>().join(",")));for a in args{self.m23_value(a)}},
   Tag::Proj|Tag::MData=>self.m23_value(V::of_field(n.c)),
   Tag::Pi=>self.m23_value(V::of_field(n.d)), Tag::Const=>{self.m23_name(NameId(n.a));let ls=self.st.levels(LevelsId(n.b));for &l in ls{self.m23_level(l)};add(format!("U {} {}",v.0,if ls.is_empty(){"-".to_string()}else{ls.iter().map(|l|l.0.to_string()).collect::<Vec<_>>().join(",")}));},Tag::Sort=>self.m23_level(LevelId(n.a)),
   Tag::PiTyped|Tag::Expansion=>{self.m23_value(V::of_field(n.b));self.m23_value(V::of_field(n.c));self.m23_value(V::of_field(n.d));},
   Tag::LetTyped=>{self.m23_value(V::of_field(n.b));self.m23_value(V::of_field(n.c));},
   _=>{}
  }
 }
 pub(super) fn m23_begin(&self,mode:&str,l:V,r:V)->usize{
  if !active(){return 0}
  self.m30_val(l);self.m30_val(r);let scope=self.m30_ctx();
  let mut ls=vec![];
  for &v in self.lctx.opened(){let n=self.node(v);let d=&self.lctx[n.a as usize];self.m23_value(v);self.m23_value(d.ty);self.m23_value(d.val);ls.push(format!("{}:{}:{}",v.0,d.ty.0,d.val.0));}
  let ctx=if ls.is_empty(){"-".to_string()}else{ls.join(",")};
  CAP.with(|c|{let mut c=c.borrow_mut();let a=c.as_mut().unwrap();a.n+=1;let id=a.n;let parent=a.stack.last().copied().unwrap_or(0);a.rows.push(format!("B {id} {parent} {mode} {} {} {ctx}",l.0,r.0));a.rows.push(format!("FC {id} {scope}"));a.stack.push(id);a.modes.push(mode.to_string());a.frames.push(Frame{mode:mode.into(),l:l.0,r:r.0,marks:vec![],args:None,memo:vec![],hits:vec![],children:vec![]});id})
 }
}

fn ordered(l:u32,r:u32)->(u32,u32){if l<=r{(l,r)}else{(r,l)}}
fn validate_frame(f:&Frame,out:Option<u32>)->bool{
 if f.mode=="T" {
  return out.is_none_or(|o|f.marks.iter().any(|(rule,l,r)|matches!(rule.as_str(),"type-node"|"type-cache")&&*l==f.l&&*r==o))
 }
 if out!=Some(1){return out.is_none_or(|x|x==0)}
 let cs=&f.children;
 match f.mode.as_str(){
  "A"=>{let Some((a,t,d))=f.args else{return false};
   (a,d)==(f.l,f.r)&&cs.len()==if t==d{1}else{2}&&cs.first().is_some_and(|c|c.mode=="T"&&c.l==a&&c.out==Some(t))&&(t==d||cs.get(1).is_some_and(|c|c.mode=="E"&&c.l==t&&c.r==d&&c.out==Some(1)))},
  "E"=>{
   if f.marks.last().is_some_and(|(x,_,_)|x=="id"){return f.l==f.r&&cs.is_empty()}
   if !f.hits.is_empty(){return f.hits.contains(&ordered(f.l,f.r))&&cs.is_empty()}
   f.memo.contains(&ordered(f.l,f.r))&&cs.len()==1&&cs[0].mode=="C"&&cs[0].l==f.l&&cs[0].r==f.r&&cs[0].out==Some(1)
  },
  "C"=>f.marks.last().is_some_and(|(k,_,_)|matches!(k.as_str(),"quick"|"bool-true"|"quick-reduced"|"proof-irrel"|"lazy"|"constant"|"local"|"proj"|"reduce"|"app"|"eta"|"eta-struct"|"unit-like")),
  _=>false
 }
}

#[derive(Default)]
struct Eval29 {
    next:usize,
    stack:Vec<usize>,
    exprs:HashSet<u32>,
    subs:HashSet<u32>,
    vals:HashSet<u32>,
}
thread_local!{static E29:RefCell<Eval29>=RefCell::new(Eval29::default());}
fn csv29(xs:impl Iterator<Item=u32>)->String{
  let v=xs.map(|x|x.to_string()).collect::<Vec<_>>().join(",");
  if v.is_empty(){"-".into()}else{v}
}
pub(super) fn m29_mark(k:&str){
    if !active(){return}
    let id=E29.with(|e|e.borrow().stack.last().copied().unwrap_or(0));
    assert_ne!(id,0);add(format!("ZK {id} {k}"));
}
impl<const OVERLAY:bool,const FLAT:bool,L:EnvLoader> Vk<'_,OVERLAY,FLAT,L>{
    fn m29_expr(&self,e:ExprId){
        if !E29.with(|q|q.borrow_mut().exprs.insert(e.0)){return}
        let n=self.ex(e);
        let cl=u8::from(n.is_closed());
        use slean_term::Shape;
        match n.shape(){
            Shape::Sort(l)=>{self.m23_level(l);add(format!("ZX {} {cl} sort {}",e.0,l.0))},
            Shape::Const(c,ls)=>{self.m23_name(c);let ls=self.st.levels(ls);for &l in ls{self.m23_level(l)};add(format!("ZX {} {cl} const {} {}",e.0,c.0,csv29(ls.iter().map(|l|l.0))))},
            Shape::NatSmall(x)=>add(format!("ZX {} {cl} nat {}",e.0,x)),
            Shape::NatBig(x)=>add(format!("ZX {} {cl} nat {}",e.0,self.st.nat(x))),
            Shape::App(f,a)=>{self.m29_expr(f);self.m29_expr(a);add(format!("ZX {} {cl} app {} {}",e.0,f.0,a.0))},
            _=>add(format!("ZX {} {cl} unsupported {:?}",e.0,n.kind()))
        }
    }
    fn m29_sub(&self,s:Sub){
        if !E29.with(|q|q.borrow_mut().subs.insert(s.0)){return}
        if s==Sub::ID{add(format!("ZU {} - -",s.0));return}
        let (ps,vs)=&self.sub_args[s.0 as usize];
        assert_eq!(ps.len(),vs.len());
        for &p in ps {self.m23_name(p)}
        for &v in vs {self.m23_level(v)}
        add(format!("ZU {} {} {}",s.0,csv29(ps.iter().map(|p|p.0)),csv29(vs.iter().map(|v|v.0))));
    }
    fn m29_val(&self,v:V){
        if v.is_none()||!E29.with(|q|q.borrow_mut().vals.insert(v.0)){return}
        self.m23_value(v);
        let n=self.node(v);
        if n.open||n.binds{return}
        match n.tag{
          Tag::App=>{
            self.m29_val(V::of_field(n.a));
            let len=super::own_args(n.c) as usize;
            let start=n.b as usize;
            let own=&self.spine[start..start+len];
            let prev=if n.c>super::SPINE_PART{Some(self.spine[start-1])}else{None};
            if let Some(p)=prev{self.m29_val(p)}
            for &a in own{self.m29_val(a)}
            add(format!("ZW {} {} {} {} {}",v.0,n.a,n.c,prev.map_or("-".into(),|x|x.0.to_string()),csv29(own.iter().map(|a|a.0))));
          },
          Tag::NatBig=>add(format!("ZN {} {}",v.0,self.big(n.a))),
          _=>()
        }
    }
    pub(super) fn m29_begin(&self,e:ExprId,n:&slean_term::ExprNode,env:EnvId,sub:Sub)->usize{
        if !active(){return 0}
        assert_eq!(*n,*self.ex(e));
        let (id,parent)=E29.with(|q|{let mut q=q.borrow_mut();q.next+=1;let id=q.next;let p=q.stack.last().copied().unwrap_or(0);q.stack.push(id);(id,p)});
        self.m29_expr(e);
        self.m29_sub(sub);
        add(format!("ZB {} {} {} {} {} {}",id,parent,e.0,if n.is_closed(){0}else{env.0},sub.0,u8::from(n.is_closed())));
        id
    }
    pub(super) fn m29_end(&self,id:usize,out:Option<V>){
        if id==0{return}
        if let Some(v)=out{self.m29_val(v)}
        E29.with(|q|assert_eq!(q.borrow_mut().stack.pop(),Some(id)));
        add(format!("ZD {} {}",id,out.map_or("-".into(),|v|v.0.to_string())));
    }
}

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
 pub(super) fn m30_val(&self,v:V){
  if v.is_none()||v==self.w.unread||!C30.with(|q|q.borrow_mut().vals.insert(v.0)){return}
  self.m23_value(v);
  let n=self.node(v);
  match n.tag {
   Tag::Lam|Tag::Pi=>{
    self.m30_expr(ExprId(n.a));self.m30_env(EnvId::of_field(n.b));self.m29_sub(Sub(n.c));
    if n.tag==Tag::Pi{self.m30_val(V::of_field(n.d))}
    add(format!("YL {} {:?} {} {} {} {}",v.0,n.tag,n.a,n.b,n.c,if n.tag==Tag::Pi{n.d.to_string()}else{"-".into()}));
   },
   Tag::PiTyped=>{
    self.m30_expr(ExprId(n.a));
    self.m30_val(V::of_field(n.b));self.m30_val(V::of_field(n.c));self.m30_val(V::of_field(n.d));
    add(format!("YT {} {} {} {} {}",v.0,n.a,if V::of_field(n.b).is_none(){"-".into()}else{n.b.to_string()},n.c,n.d));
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
