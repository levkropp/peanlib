//! Exact source guard for the narrow reviewed lexical operational models.
use std::{env, fs, path::Path, process::Command};
fn pin(root: &Path, rel: &str, id: &str) {
    let r=Command::new("git").current_dir(root).args(["hash-object",rel]).output().unwrap();
    assert!(r.status.success());
    assert_eq!(String::from_utf8(r.stdout).unwrap().trim(),id,"source pin {rel}");
    println!("pinned {rel} {id}");
}
fn main(){
    let args:Vec<String>=env::args().collect();
    assert_eq!(args.len(),2,"usage: source_tie <research checkout>");
    let root=Path::new(&args[1]);
    let head=Command::new("git").current_dir(root).args(["rev-parse","HEAD"]).output().unwrap();
    assert!(head.status.success());
    assert_eq!(String::from_utf8(head.stdout).unwrap().trim(),"a4a914958b8daf0f66f02625f6a7455b61d6ac00");
    pin(root,"engines/slean-base/src/json.rs","968f5f536b81d32b4a959c842ac5696cc6198c6a");
    pin(root,"engines/slean-olean/src/ndjson/write.rs","bbe211cc6345c09f756539eb7305a9d9e538abc4");
    pin(root,"engines/slean-olean/src/ndjson/restricted.rs","ce99e6200865881a5cf6ddf1c3bafbc805cf357f");
    let json=fs::read_to_string(root.join("engines/slean-base/src/json.rs")).unwrap();
    let json=json.replace("\r\n","\n");
    let esc=json.split("pub fn escape(s: &str, out: &mut impl Out) {").nth(1).unwrap().split("\n}\n").next().unwrap();
    assert_eq!(esc,r#"
    let mut rest = s;
    while let Some(at) = rest
        .bytes()
        .position(|c| c < 0x20 || c == b'"' || c == b'\\')
    {
        out.put(&rest[..at]);
        match rest.as_bytes()[at] {
            b'"' => out.put("\\\""),
            b'\\' => out.put("\\\\"),
            b'\n' => out.put("\\n"),
            b'\r' => out.put("\\r"),
            c => {
                let digits = "0123456789abcdef";
                let digit = |d: u8| &digits[usize::from(d)..usize::from(d) + 1];
                out.put("\\u00");
                out.put(digit(c >> 4));
                out.put(digit(c & 15));
            }
        }
        rest = &rest[at + 1..];
    }
    out.put(rest);"#);
    let string=json.split("pub fn string(s: &str, out: &mut impl Out) {").nth(1).unwrap().split("\n}\n").next().unwrap();
    assert_eq!(string,r#"
    out.put("\"");
    escape(s, out);
    out.put("\"");"#);
    let w=fs::read_to_string(root.join("engines/slean-olean/src/ndjson/write.rs")).unwrap().replace("\r\n","\n");
    let u=w.split("pub fn u64(out: &mut Vec<u8>, n: u64) {").nth(1).unwrap().split("\n}\n").next().unwrap();
    assert_eq!(u,r#"
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    let mut n = n;
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[i..]);"#);
    let num=w.split("pub fn num(out: &mut Vec<u8>, n: Num<'_>) {").nth(1).unwrap().split("\n}\n").next().unwrap();
    assert_eq!(num,r#"
    match n {
        Num::Small(v) => u64(out, v),
        Num::Digits(d) => out.extend_from_slice(d.as_bytes()),
    }"#);
    println!("Exact lexical loops recognized: arbitrary bytes and decimal left inverse; Num::Digits canonical precondition required.");
    for f in ["u64_array","bool","binder_info","hints","safety","quot_kind","name_str","name_num","level_succ","level_max","level_param","expr_bvar","expr_sort","expr_const","expr_app","binder","expr_lam","expr_pi","expr_let","expr_proj","expr_nat","expr_str","expr_mdata","decl","meta"] {
        assert!(w.contains(&format!("fn {f}(")) || w.contains(&format!("fn {f}<")));
    }
    println!("Pinned writer schema families present; full typed schema semantics not established by this source guard.");
}

