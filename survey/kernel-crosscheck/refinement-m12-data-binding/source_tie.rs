//! Explicit source-link guard, not a general Rust/compiler proof.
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
        ("engines/slean-olean/src/ndjson/data_binding.rs","6eb5f816c9a319d9e422347617d6b080868d5bc9"),
        ("engines/slean-olean/src/ndjson/baseline_research.rs","5ead93d1ef6289f90c9a725ae3bddc57f5c12ade"),
        ("engines/slean-olean/src/ndjson/alpha_research.rs","614fbabd1690d84960a57ba9cbf4c0d93e3418eb"),
        ("engines/slean-olean/examples/m12_projector.rs","ee126e33eb9a69a90d249dbbd56b035947c8436a"),
        ("engines/slean-olean/examples/m12_expected_verified.ndjson","8ea2c060ce13546642d69a28cc9956dd9d4e94f3"),
        ("engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f"),
        ("engines/slean-olean/src/ndjson/baseline_replay_core.ndjson","adae9b1b832d5e132f095c7e9269a806693f6d0a"),
        ("engines/slean-term/src/terms.rs","0ced1232a25b0664dd673fb79241434d625131a9")
    ]{pin(r,f,h)}
    let s=fs::read_to_string(r.join("engines/slean-olean/src/ndjson/data_binding.rs")).unwrap().chars().filter(|c|!c.is_whitespace()).collect::<String>();
    for w in [
        r#"constTARGET:&[&str]=&["Replay","verified"];"#,
        r#"constFORM:&[&str]=&["Replay","target"];"#,
        r#"constCERT:&[&str]=&["Replay","certificate"];"#,
        "find_decl(export,TARGET)?",
        "thm.cval.name!=part.target()",
        "find_decl(export,FORM)?",
        "find_decl(export,CERT)?",
        "const_spine(t,thm.cval.ty)?",
        r#"exact_name(t,head,&["Eq"])"#,
        "t.level_view(t.levels(ls)[0])!=LevelView::Succ(LevelId::ZERO)",
        r#"exact_name(t,h,&["Peanis","accept"])"#,
        r#"exact_const(t,a[0],&["Peanis","Theory","pa"],Some(&stock))"#,
        "exact_const(t,a[1],FORM,None)",
        "exact_const(t,a[2],CERT,None)",
        "Ok((goal.value,cert.value,stock))",
        "ExprView::App(f,a)=>walk.extend([(a,false),(f,false)])",
        "if!stock.contains(&n)||!t.levels(ls).is_empty()",
        "rows.push(row)",
        "ids.insert(e,at)",
        "letpart=session.partition(candidate,independently_authenticated_expected,&target)?",
        "project(&part.export().store,[goal,proof],&stock)"
    ]{assert!(s.contains(w),"missing exact source witness {w}")}
    let e=fs::read_to_string(r.join("engines/slean-olean/examples/m12_projector.rs")).unwrap().chars().filter(|c|!c.is_whitespace()).collect::<String>();
    for w in [
        r#"constEXPECTED:&[u8]=include_bytes!("m12_expected_verified.ndjson");"#,
        "ifargs.next().is_some()",
        "ifraw!=EXPECTED",
        "bind_verified_candidate(&session,&raw,EXPECTED)?",
        "io::stdout().lock().write_all(bytes.as_bytes())"
    ] {assert!(e.contains(w),"missing projector envelope witness {w}")}
    println!("Exact root selection, statement spine, fixed constructor projection and direct authenticated demo stdout witnesses recognized.");
}

