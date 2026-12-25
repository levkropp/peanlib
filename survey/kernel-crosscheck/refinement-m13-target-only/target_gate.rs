//! M13 experimental target-only checker transport. Candidate supplies ONLY
//! untrusted constructor proof DAG. The authorized PA goal is fixed at build
//! time from an independently parsed exact task, never caller-controlled.
//! This gate is not the semantic proof checker; it produces a strict stream
//! directly to the independently stock-proved PA checker.
#![forbid(unsafe_code)]
use std::{fmt::Write as _,io::{self,Write as _}};
type R<T>=Result<T,String>;
const TARGET:&[u8]=include_bytes!("authorized-target.txt");
const TASK:&[u8]=include_bytes!("task.json");
const TASK_SHA:&str="f3092fd8da7e2fd72f22c50e50510bf027d5e7c1add85612f1c9882ac3e37027";
const MAX_BYTES:u64=128*1024*1024;
const MAX_ROWS:usize=2_000_000;
const MAX_LITERAL_DIGITS:usize=4096;
#[derive(Debug,Eq,PartialEq)]
enum Row { Nat(String),Const(usize),App(usize,usize) }
struct Part { rows:Vec<Row>,root:usize }
fn canonical(s:&str)->bool{
    !s.is_empty()&&s.len()<=MAX_LITERAL_DIGITS&&s.as_bytes().iter().all(u8::is_ascii_digit)
        &&(s=="0"||!s.starts_with('0'))
}
fn index(s:&str)->R<usize>{
    if !canonical(s){return Err("noncanonical decimal index".into())}
    s.parse::<usize>().map_err(|_|"index out of range".into())
}
fn parse_part(bytes:&[u8],header:&str,root_marker:&str)->R<Part>{
    if bytes.len() as u64>MAX_BYTES{return Err("constructor input too large".into())}
    let s=std::str::from_utf8(bytes).map_err(|_|"nonutf8 input")?;
    if !s.ends_with('\n'){return Err("missing final LF".into())}
    let mut lines=s[..s.len()-1].split('\n');
    let h=lines.next().ok_or("missing header")?.split(' ').collect::<Vec<_>>();
    if h.len()!=2||h[0]!=header{return Err("unexpected constructor header".into())}
    let count=index(h[1])?;
    if count==0||count>MAX_ROWS{return Err("invalid row count".into())}
    let mut rows=Vec::with_capacity(count);
    for i in 0..count{
        let line=lines.next().ok_or("missing row")?;
        if line.len()>MAX_LITERAL_DIGITS+2*32{return Err("row too long".into())}
        let r=line.split(' ').collect::<Vec<_>>();
        let row=match r.as_slice(){
            ["N",n] if canonical(n)=>Row::Nat((*n).to_owned()),
            ["C",t]=>{let tag=index(t)?;if tag>=31{return Err("unknown constructor tag".into())}Row::Const(tag)},
            ["A",f,a]=>{
                let fi=index(f)?;let ai=index(a)?;
                if fi>=i||ai>=i{return Err("not prior row IDs".into())}
                Row::App(fi,ai)
            },
            _=>return Err("bad constructor row".into())
        };
        rows.push(row);
    }
    let r=lines.next().ok_or("missing root")?.split(' ').collect::<Vec<_>>();
    if r.len()!=2||r[0]!=root_marker{return Err("unexpected root marker".into())}
    let root=index(r[1])?;
    if root>=count||lines.next().is_some(){return Err("root out of range or trailing content".into())}
    Ok(Part{rows,root})
}
fn emit_row(s:&mut String,r:&Row,offset:usize)->R<()>{
    match r{
        Row::Nat(n)=>writeln!(s,"N {n}").unwrap(),
        Row::Const(t)=>writeln!(s,"C {t}").unwrap(),
        Row::App(f,a)=>{
            let f=f.checked_add(offset).ok_or("offset overflow")?;
            let a=a.checked_add(offset).ok_or("offset overflow")?;
            writeln!(s,"A {f} {a}").unwrap()
        }
    }
    Ok(())
}
fn combine(untrusted:&[u8])->R<String>{
    if TASK.len()!=693{return Err("unexpected fixed task artifact".into())}
    let target=parse_part(TARGET,"M13-TARGET-1","T")?;
    let cert=parse_part(untrusted,"M13-CERT-1","P")?;
    let offset=target.rows.len();
    if offset!=168||target.root!=167{return Err("unexpected authorized target rows".into())}
    let count=offset.checked_add(cert.rows.len()).ok_or("row count overflow")?;
    if count>MAX_ROWS{return Err("combined row count too large".into())}
    let p=offset.checked_add(cert.root).ok_or("proof root overflow")?;
    let mut out=String::new();
    writeln!(&mut out,"M12-CONSTRUCTOR-1 {count}").unwrap();
    for r in &target.rows{emit_row(&mut out,r,0)?}
    for r in &cert.rows{emit_row(&mut out,r,offset)?}
    writeln!(&mut out,"T {}",target.root).unwrap();
    writeln!(&mut out,"P {p}").unwrap();
    Ok(out)
}
fn run()->R<()>{
    let mut args=std::env::args_os().skip(1);
    let path=args.next().ok_or("expected one untrusted proof DAG path")?;
    if args.next().is_some(){return Err("only untrusted proof path is accepted".into())}
    let start=std::time::Instant::now();
    let meta=std::fs::metadata(&path).map_err(|e|e.to_string())?;
    if meta.len()>MAX_BYTES{return Err("proof DAG too large".into())}
    let bytes=std::fs::read(&path).map_err(|e|e.to_string())?;
    let out=combine(&bytes)?;
    io::stdout().lock().write_all(out.as_bytes()).map_err(|e|e.to_string())?;
    eprintln!("M13 target-only task_sha256={TASK_SHA} untrusted_certificate_bytes={} gate_ms={:.2}",bytes.len(),start.elapsed().as_secs_f64()*1000.0);
    Ok(())
}
fn main(){if let Err(e)=run(){eprintln!("M13 target-only rejected: {e}");std::process::exit(1)}}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn strict_proof_only(){
        let x=combine(b"M13-CERT-1 1\nC 18\nP 0\n").unwrap();
        assert!(x.starts_with("M12-CONSTRUCTOR-1 169\n"));
        assert!(x.ends_with("C 18\nT 167\nP 168\n"));
        for bad in [
            b"M13-CERT-1 1\nC 31\nP 0\n".as_slice(),
            b"M13-CERT-1 1\nA 0 0\nP 0\n",
            b"M13-CERT-1 1\nN 00\nP 0\n",
            b"M13-CERT-1 1\nC 18\nT 0\n",
            b"M13-CERT-1 1\nC 18\nP 1\n",
            b"M13-CERT-1 1\nC 18\nP 0\nT 0\n",
            b"M13-CERT-1 1\nC 18\nP 0",
            b"M13-TARGET-1 1\nC 18\nP 0\n",
        ]{assert!(combine(bad).is_err(),"{bad:?}")}
    }
    #[test]
    fn offset_cannot_reference_fixed_target(){
        let x=combine(b"M13-CERT-1 3\nC 21\nC 19\nA 0 1\nP 2\n").unwrap();
        assert!(x.ends_with("C 21\nC 19\nA 168 169\nT 167\nP 170\n"));
    }
}

