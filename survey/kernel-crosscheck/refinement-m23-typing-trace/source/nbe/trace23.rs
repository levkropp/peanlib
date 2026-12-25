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
pub fn begin_trace(){CAP.with(|c|{assert!(c.borrow().is_none());*c.borrow_mut()=Some(Capture{rows:vec![],stack:vec![],modes:vec![],n:0,seen:HashSet::new(),seen_names:HashSet::new(),seen_levels:HashSet::new(),success:HashSet::new(),type_success:HashMap::new(),failed:None,final_root:0,frames:vec![],roots:vec![],root_values:None})})}
pub fn finish_trace()->Result<Vec<String>,String>{CAP.with(|c|{let a=c.borrow_mut().take().ok_or("trace disabled")?;if let Some(err)=a.failed{return Err(err)};if !a.stack.is_empty()||a.final_root!=1{return Err(format!("trace incomplete frames={} roots={}",a.stack.len(),a.final_root))};let (t,vt)=a.root_values.ok_or("missing expected/inferred")?;
if t!=vt || a.roots.len()!=2 || a.roots[0].mode!="T" || a.roots[0].l!=t || a.roots[1].mode!="T" ||a.roots[1].out!=Some(vt){return Err("unsupported final comparison; need exact identical native inferred and authorized type".into())}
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
  self.m23_value(l);self.m23_value(r);
  let mut ls=vec![];
  for &v in self.lctx.opened(){let n=self.node(v);let d=&self.lctx[n.a as usize];self.m23_value(v);self.m23_value(d.ty);self.m23_value(d.val);ls.push(format!("{}:{}:{}",v.0,d.ty.0,d.val.0));}
  let ctx=if ls.is_empty(){"-".to_string()}else{ls.join(",")};
  CAP.with(|c|{let mut c=c.borrow_mut();let a=c.as_mut().unwrap();a.n+=1;let id=a.n;let parent=a.stack.last().copied().unwrap_or(0);a.rows.push(format!("B {id} {parent} {mode} {} {} {ctx}",l.0,r.0));a.stack.push(id);a.modes.push(mode.to_string());a.frames.push(Frame{mode:mode.into(),l:l.0,r:r.0,marks:vec![],args:None,memo:vec![],hits:vec![],children:vec![]});id})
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
