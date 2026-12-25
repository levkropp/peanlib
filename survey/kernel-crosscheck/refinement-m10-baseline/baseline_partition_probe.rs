#![forbid(unsafe_code)]
use slean_olean::ndjson::{alpha_research::baseline_research::{partition_fixed,BlockClass},restricted::NamePart};
use slean_term::Terms;
fn main(){
    let a:Vec<_>=std::env::args().collect();
    assert!(a.len()>=3&&a.len()%2==1);
    for pair in a[1..].chunks(2){
        let candidate=std::fs::read(&pair[0]).unwrap();
        // This example uses the independently authenticated stock fixture as
        // expected candidate bytes; not the general authentication mechanism.
        let expected=std::fs::read(&pair[0]).unwrap();
        let target=pair[1].split('.').map(|s|NamePart::Str(s.into())).collect::<Vec<_>>();
        let p=partition_fixed(&candidate,&expected,&target).unwrap();
        let mut n=[0usize;3];let mut blocks=[0usize;3];
        for b in p.blocks(){
            let i=match b.class(){BlockClass::StockMatched=>0,BlockClass::NewConstant=>1,BlockClass::NewInductive=>2};
            n[i]+=b.names().len();blocks[i]+=1;
            if b.names().contains(&p.target()){assert_eq!(b.class(),BlockClass::NewConstant)}
        }
        println!("{} matched={} new_constant={} new_inductive_members={} block_counts={:?} exact_target={}",pair[1],n[0],n[1],n[2],blocks,p.export().store.name_to_string(p.target()));
        let mut bad=candidate.clone();bad[0]^=1;assert!(partition_fixed(&bad,&expected,&target).is_err());
    }
}

