//! Narrow research source-to-model recognizer; not a compiler correctness proof.
use std::{env,fs,path::Path,process::Command};
fn pin(root:&Path,file:&str,id:&str) {
    let o=Command::new("git").current_dir(root).args(["hash-object",file]).output().unwrap();
    assert!(o.status.success());
    assert_eq!(String::from_utf8(o.stdout).unwrap().trim(),id,"source pin {file}");
    println!("pinned {file} {id}");
}
fn main(){
    let a:Vec<_>=env::args().collect();assert_eq!(a.len(),2);
    let r=Path::new(&a[1]);
    let h=Command::new("git").current_dir(r).args(["rev-parse","HEAD"]).output().unwrap();
    assert!(h.status.success());assert_eq!(String::from_utf8(h.stdout).unwrap().trim(),"a4a914958b8daf0f66f02625f6a7455b61d6ac00");
    for (f,h) in [
        ("engines/slean-olean/src/ndjson/alpha_research.rs","8814671f90f99705ec7c62d437e0425cfa2c5bb4"),
        ("engines/slean-olean/src/ndjson/mod.rs","11916a22d3ccebdb80c59a48b35ab39a4fda60cb"),
        ("engines/slean-olean/examples/alpha_probe.rs","23d0a1befc45867fa6d77152c2f00b3c250bfa9f"),
        ("engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f"),
        ("engines/slean-olean/src/ndjson/write.rs","bbe211cc6345c09f756539eb7305a9d9e538abc4"),
        ("engines/slean-term/src/decl.rs","ac9b983db9b9b478d4c1ef3af904ca8875c5c34e"),
        ("engines/slean-term/src/form.rs","5068aed46d883da3d4a8f5c1b9bf83225e35573a"),
        ("engines/slean-term/src/terms.rs","0ced1232a25b0664dd673fb79241434d625131a9"),
        ("engines/slean-term/src/node.rs","91f7e81c9adc09ae543dedbd69a9ffa958820ea4")
    ]{pin(r,f,h)}
    let s=fs::read_to_string(r.join("engines/slean-olean/src/ndjson/alpha_research.rs")).unwrap().chars().filter(|c|!c.is_whitespace()).collect::<String>();
    for witness in [
        "Ok(*m.entry(key).or_insert(n))",
        "letn=I::try_from(m.len()).map_err",
        "NameView::Str(p,s)=>N::Str(self.ns[&p],self.t.str(s).to_string())",
        "LevelView::Param(n)=>L::Param(self.n(n)?)",
        "ExprView::BVar(j)=>E::BVar(j)",
        "ExprView::Lam(_,a,b,bi)=>E::Lam(self.es[&a],self.es[&b],bi)",
        "ExprView::Pi(_,a,b,bi)=>E::Pi(self.es[&a],self.es[&b],bi)",
        "ExprView::Let(_,a,v,b,nd)=>E::Let(self.es[&a],self.es[&v],self.es[&b],nd)",
        "ExprView::Proj(n,j,a)=>E::Proj(self.n(n)?,j,self.es[&a])",
        "ExprView::MData(m,a)ifself.t.mdata(m).0.is_empty()=>E::MDataEmpty(self.es[&a])",
        "letbound=read_bound(candidate,expected,target)?;",
        "lettyped=d.clone().map(&mutmap)?;",
        "write::decl(&mutwriter_bytes,&typed,|c|Num::Small(u64::from(*c)));",
        "Some((_,v))if*v==val=>out.identical.push(name)"
    ] {assert!(s.contains(witness),"missing exact audited source operation {witness}")}
    println!("Exact paired alpha interning, binder-only omission, complete Parts::map, actual writer prehash and typed equality witnesses recognized.");
}

