//! Exact source guard for M11 fixed baseline union + rule authorization.
use std::{env,fs,path::Path,process::Command};
fn pin(root:&Path,rel:&str,id:&str){
    let p=Command::new("git").current_dir(root).args(["hash-object",rel]).output().unwrap();
    assert!(p.status.success());assert_eq!(String::from_utf8(p.stdout).unwrap().trim(),id,"source pin {rel}");
    println!("pinned {rel} {id}");
}
fn main(){
    let a:Vec<_>=env::args().collect();assert_eq!(a.len(),2);let r=Path::new(&a[1]);
    let p=Command::new("git").current_dir(r).args(["rev-parse","HEAD"]).output().unwrap();
    assert!(p.status.success());assert_eq!(String::from_utf8(p.stdout).unwrap().trim(),"a4a914958b8daf0f66f02625f6a7455b61d6ac00");
    for (f,h) in [
        ("engines/slean-olean/src/ndjson/baseline_research.rs","d6aae247893a763c5fdad75108c4762bfad1e4e9"),
        ("engines/slean-olean/src/ndjson/alpha_research.rs","614fbabd1690d84960a57ba9cbf4c0d93e3418eb"),
        ("engines/slean-olean/src/ndjson/baseline_zero_add.ndjson","99bd66c8604e298a4c61e1e57fd433747ba9d721"),
        ("engines/slean-olean/src/ndjson/baseline_replay_core.ndjson","adae9b1b832d5e132f095c7e9269a806693f6d0a"),
        ("engines/slean-olean/src/ndjson/baseline_rules_stock.ndjson","580aca56229e6fc0f58eaec31a08f7df212d8d89"),
        ("engines/slean-olean/src/ndjson/baseline_rules_peanis.ndjson","df60435225ab794500f1e908ddeae7e5ac031d6f"),
        ("engines/slean-olean/examples/baseline_session_probe.rs","c565f77dcb18a3ec4aa26603d4674ee7ccc5c729"),
        ("engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f"),
        ("engines/slean-olean/src/ndjson/write.rs","bbe211cc6345c09f756539eb7305a9d9e538abc4"),
        ("engines/slean-term/src/decl.rs","ac9b983db9b9b478d4c1ef3af904ca8875c5c34e"),
        ("engines/slean-term/src/terms.rs","0ced1232a25b0664dd673fb79241434d625131a9")
    ]{pin(r,f,h)}
    let s=fs::read_to_string(r.join("engines/slean-olean/src/ndjson/baseline_research.rs")).unwrap().chars().filter(|c|!c.is_whitespace()).collect::<String>();
    for w in [
        r#"constREPLAY_CORE:&[u8]=include_bytes!("baseline_replay_core.ndjson");"#,
        r#"constSTOCK_RULE_EXPORT:&[u8]=include_bytes!("baseline_rules_stock.ndjson");"#,
        r#"constPEANIS_RULE_EXPORT:&[u8]=include_bytes!("baseline_rules_peanis.ndjson");"#,
        "manifest_one(&mutcanonical,FIXED_BASELINE,&FIXED_TARGET,338)?",
        "manifest_one(&mutbase.canonical,REPLAY_CORE,&REPLAY_CORE_TARGET,520)?",
        "if*prior!=decl",
        "partition_using(self.canonical.clone(),&self.fixed,candidate,expected,target",
        "STOCK_RULES.as_slice(),84usize",
        "CHECKER_RULES.as_slice(),363usize",
        "base.rule_sources.push(rule_source(bound,namespace,roots)?)",
        "verify_rfl_alias(&bound.export)?",
        "if!exact_name(t,h,&[\"Eq\"])||!exact_name(t,vhead,&[\"Eq\",\"refl\"])",
        "ExprView::BVar(1)",
        "if!exact_name(t,h,&[\"Eq\"])||!exact_name(t,v,&[\"rfl\"])",
        "args[0]!=vs[0]",
        "(vs[1]!=args[1]&&vs[1]!=args[2])",
        "forrootinroots",
        "restricted::read_bound(candidate,expected,target)?",
        "ifmatching==a.names.len()&&!target_here",
        "if!a.external.iter().all(|n|stock_prefix.contains(n))"
    ]{assert!(s.contains(w),"missing exact source witness {w}")}
    println!("Exact immutable fixed union, conflict rejection, clone-on-candidate, explicit stock reflexivity roots and prior partition operations recognized.");
}

