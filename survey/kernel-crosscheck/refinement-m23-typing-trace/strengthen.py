from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text(encoding="utf-8-sig")
s=s.replace('struct Capture {','''#[derive(Clone)]
struct Child{mode:String,l:u32,r:u32,out:Option<u32>}
struct Frame{mode:String,l:u32,r:u32,marks:Vec<(String,u32,u32)>,args:Option<(u32,u32,u32)>,memo:Vec<(u32,u32)>,hits:Vec<(u32,u32)>,children:Vec<Child>}
struct Capture {''')
s=s.replace('final_root:usize','final_root:usize, frames:Vec<Frame>, roots:Vec<Child>, root_values:Option<(u32,u32)>')
s=s.replace('final_root:0','final_root:0,frames:vec![],roots:vec![],root_values:None')
s=s.replace('Ok(a.rows)})}','''let (t,vt)=a.root_values.ok_or("missing expected/inferred")?;
if t!=vt || a.roots.len()!=2 || a.roots[0].mode!="T" || a.roots[0].l!=t || a.roots[1].mode!="T" ||a.roots[1].out!=Some(vt){return Err("unsupported final comparison; need exact identical native inferred and authorized type".into())}
Ok(a.rows)})}''')
s=s.replace('a.rows.push(format!("K {id} {rule} {} {}",l.0,r.0));match','a.rows.push(format!("K {id} {rule} {} {}",l.0,r.0));a.frames.last_mut().unwrap().marks.push((rule.to_string(),l.0,r.0));match')
s=s.replace('if kind=="M"{a.success.insert(p);}else if !a.success.contains(&p){bad(a,format!("equality memo lacks trace insert {p:?}"))}','''if kind=="M"{
let frame=a.frames.last_mut().unwrap();
if !frame.children.iter().any(|c|c.mode=="C"&&c.l==l.0&&c.r==r.0&&c.out==Some(1)){bad(a,format!("memo insert lacks prior exact successful core {p:?}"))}
else{a.frames.last_mut().unwrap().memo.push(p);a.success.insert(p);}
}else if !a.success.contains(&p){bad(a,format!("equality memo lacks trace insert {p:?}"))}else{a.frames.last_mut().unwrap().hits.push(p);}''')
s=s.replace('s.rows.push(format!("P {id} {} {} {}",a.0,t.0,d.0))','s.rows.push(format!("P {id} {} {} {}",a.0,t.0,d.0));let f=s.frames.last_mut().unwrap();if f.args.replace((a.0,t.0,d.0)).is_some(){bad(s,"duplicate argument event".into())}')
s=s.replace('a.final_root+=1;a.rows.push','a.final_root+=1;a.root_values=Some((expected.0,inferred.0));a.rows.push')
s=s.replace('a.rows.push(format!("D {id} {} {}",mode,out.map_or("-".to_string(),|x|x.to_string())))','''a.rows.push(format!("D {id} {} {}",mode,out.map_or("-".to_string(),|x|x.to_string())));
let f=a.frames.pop().unwrap();
let child=Child{mode:f.mode.clone(),l:f.l,r:f.r,out};
if !validate_frame(&f,out){bad(a,format!("frame {id} {mode} structural premises failed"));}
if let Some(p)=a.frames.last_mut(){p.children.push(child)}else{a.roots.push(child)}''')
s=s.replace('a.modes.push(mode.to_string());id','a.modes.push(mode.to_string());a.frames.push(Frame{mode:mode.into(),l:l.0,r:r.0,marks:vec![],args:None,memo:vec![],hits:vec![],children:vec![]});id')
s+='''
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
'''
p.write_text(s,encoding='utf8')
