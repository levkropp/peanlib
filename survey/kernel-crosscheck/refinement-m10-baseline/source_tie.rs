//! Narrow exact source guard for M10 model mapping, not a Rust/MIR verifier.
use std::{env,fs,path::Path,process::Command};
fn pin(root:&Path,rel:&str,id:&str){
    let p=Command::new("git").current_dir(root).args(["hash-object",rel]).output().unwrap();
    assert!(p.status.success());assert_eq!(String::from_utf8(p.stdout).unwrap().trim(),id,"source pin {rel}");
    println!("pinned {rel} {id}");
}
fn main(){
    let a:Vec<_>=env::args().collect();assert_eq!(a.len(),2);
    let r=Path::new(&a[1]);
    let p=Command::new("git").current_dir(r).args(["rev-parse","HEAD"]).output().unwrap();
    assert!(p.status.success());assert_eq!(String::from_utf8(p.stdout).unwrap().trim(),"a4a914958b8daf0f66f02625f6a7455b61d6ac00");
    for (f,h) in [
        ("engines/slean-olean/src/ndjson/baseline_research.rs","3ab14d1ea83820d3d016c949c770301002fc0290"),
        ("engines/slean-olean/src/ndjson/alpha_research.rs","1883bb587562499af306ebcac91534eac5d903d5"),
        ("engines/slean-olean/src/ndjson/baseline_zero_add.ndjson","99bd66c8604e298a4c61e1e57fd433747ba9d721"),
        ("engines/slean-olean/examples/baseline_partition_probe.rs","f783ba39944ce8bb908622eef0f7217313d992ea"),
        ("engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f"),
        ("engines/slean-olean/src/ndjson/write.rs","bbe211cc6345c09f756539eb7305a9d9e538abc4"),
        ("engines/slean-term/src/decl.rs","ac9b983db9b9b478d4c1ef3af904ca8875c5c34e"),
        ("engines/slean-term/src/terms.rs","0ced1232a25b0664dd673fb79241434d625131a9"),
    ]{pin(r,f,h)}
    let file=r.join("engines/slean-olean/src/ndjson/baseline_zero_add.ndjson");
    assert_eq!(fs::metadata(file).unwrap().len(),734299);
    let s=fs::read_to_string(r.join("engines/slean-olean/src/ndjson/baseline_research.rs")).unwrap().chars().filter(|c|!c.is_whitespace()).collect::<String>();
    for w in [
        r#"constFIXED_BASELINE:&[u8]=include_bytes!("baseline_zero_add.ndjson");"#,
        "restricted::read_bound(FIXED_BASELINE,FIXED_BASELINE,&target)?",
        "ifout.len()!=338",
        "if!permitted(&c)||!declared.insert(c.name())",
        "t.for_each_expr(|i,n|",
        "ift.expr(e).loose_bvar_range()!=0",
        "if!prefix.contains(&n)",
        "if!inductive{returnErr",
        "prefix.extend(names.iter().copied())",
        "ifprefix!=declared",
        "lettyped=d.clone().map(local)?",
        "write::decl(&mutwriter_bytes,&typed,|c|Num::Small(u64::from(*c)))",
        "letfixed=manifest_fixed(&mutcanonical)?",
        "letbound=restricted::read_bound(candidate,expected,target)?",
        "if*prior!=val",
        "ifmatching==a.names.len()&&!target_here",
        "if!a.external.iter().all(|n|stock_prefix.contains(n))",
        "stock_prefix.extend(a.names.iter().copied())",
        "ifmatching!=0&&!(target_here&&a.names.len()==1&&matching==1)",
        "ifblocks.len()!=bound.export.decls.len()",
    ]{assert!(s.contains(w),"missing exact source witness {w}")}
    println!("Exact fixed baseline blob and guarded partition operations recognized. Stock provenance independently established outside this pin guard.");
}

