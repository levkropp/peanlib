#![forbid(unsafe_code)]
use slean_kernel::fingerprint::Fingerprints;
use slean_olean::ndjson::restricted::{NamePart,read_bound};
use slean_term::Terms;
use std::collections::HashMap;
type Canonical=(Vec<u8>,Option<Vec<u8>>);
fn one(path:&str,target:&str)->HashMap<Vec<u8>,(String,Canonical)>{
 let b=std::fs::read(path).unwrap();
 let parts=target.split('.').map(|s|NamePart::Str(s.to_owned())).collect::<Vec<_>>();
 let bound=read_bound(&b,&b,&parts).expect("authenticated fixture decoder");
 let mut fps=Fingerprints::default();
 let mut entries=HashMap::new();
 let no_fields=|_|None;
 for d in &bound.export.decls {
  for c in d.constants() {
   if c.name()==bound.target {continue}
   let (key,statement,value)=fps.research_canonical(&bound.export.store,&no_fields,&c);
   let title=bound.export.store.name_to_string(c.name());
   assert!(entries.insert(key,(title,(statement,value))).is_none());
  }
 }
 println!("{} excluding exact target: {} baseline entries",target,entries.len());
 entries
}
fn compare(base:&HashMap<Vec<u8>,(String,Canonical)>,candidate:&HashMap<Vec<u8>,(String,Canonical)>){
 let mut identical=0;let mut absent=0;let mut different=0;let mut differing=Vec::new();let mut missing=Vec::new();
 for (k,(name,value)) in candidate{
   match base.get(k){
     Some((_,v)) if v==value=>identical+=1,
     Some(_)=>{different+=1;if differing.len()<10 {differing.push(name.clone())}},
     None=>{absent+=1;if missing.len()<10{missing.push(name.clone())}},
   }
 }
 println!("compare: exact canonical byte match={identical}; absent={absent}; changed={different}; changed_examples={differing:?}; absent_examples={missing:?}");
}
fn main(){
 let a:Vec<_>=std::env::args().collect();
 assert!(a.len()>=5 && a.len()%2==1);
 let base=one(&a[1],&a[2]);
 for pair in a[3..].chunks(2){let cand=one(&pair[0],&pair[1]);compare(&base,&cand)}
}