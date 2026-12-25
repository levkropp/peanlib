from pathlib import Path
import sys
root=Path(sys.argv[1])
d=root/"engines/slean-kernel/src/nbe"
t=d/"trace23.rs"
s=t.read_text(encoding="utf-8")
assert "struct Eval29" not in s
s=s.replace("pub fn begin_trace(){CAP.with", "pub fn begin_trace(){E29.with(|e|*e.borrow_mut()=Eval29::default());CAP.with",1)
s=s.replace("pub fn finish_trace()->Result<Vec<String>,String>{CAP.with", "pub fn finish_trace()->Result<Vec<String>,String>{if E29.with(|e|!e.borrow().stack.is_empty()){return Err(\"incomplete eval29 stack\".into())};CAP.with",1)
s+='''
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
'''
t.write_text(s,encoding="utf-8")
q=d/"eval.rs"
s=q.read_text(encoding="utf-8")
needle="    pub(super) fn eval_node(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {"
assert s.count(needle)==1
s=s.replace(needle,needle+'''
        let id=self.m29_begin(e,n,env,sub);
        let r=self.eval_node_m29_inner(e,n,env,sub);
        self.m29_end(id,r.as_ref().ok().copied());
        r
    }
    fn eval_node_m29_inner(&mut self, e: ExprId, n: &ExprNode, env: EnvId, sub: Sub) -> R<V> {''',1)
a=s.index("    fn eval_node_m29_inner")
b=s.index("    /// [",s.index("fn eval_slow",a))
body=s[a:b]
for old,new in [
 ("return self.read(env, n.raw_a());",'super::trace23::m29_mark("bvar");return self.read(env, n.raw_a());'),
 ("return Ok(V::of_field(c.2));",'super::trace23::m29_mark("closed-hit");return Ok(V::of_field(c.2));'),
 ("return Ok(V::of_field(c.3));",'super::trace23::m29_mark("open-hit");return Ok(V::of_field(c.3));'),
 ("return Ok(v);",'super::trace23::m29_mark("memo-hit");return Ok(v);'),
 ("let v = self.eval_miss(e, n, env, sub)?;",'super::trace23::m29_mark("miss");let v = self.eval_miss(e, n, env, sub)?;')]:
    assert body.count(old)==1,(old,body.count(old))
    body=body.replace(old,new,1)
s=s[:a]+body+s[b:]
q.write_text(s,encoding="utf-8")
print("instrumented eval entry/exit, branch actual marker, raw term/level/sub rows, exact value part slices")