from pathlib import Path
import sys
w,p=map(Path,sys.argv[1:3])
ex=w/"engines/slean-kernel/examples"
s=(ex/"m33_probe_worker.rs").read_text(encoding="utf-8")
def once(a,b):
 global s
 assert s.count(a)==1,(a,s.count(a))
 s=s.replace(a,b,1)
once("fn from_partition(plan:&BaselinePartition)", "fn from_partition(plan:&BaselinePartition,want:usize)")
once("this.stock.len()!=7","this.stock.len()!=want")
once("fn real_check(candidate:&[u8])","fn real_check(candidate:&[u8],term:bool)")
# exact fixed two stock independent authorities; no caller-provided expected bytes.
once('let plan=session.partition(candidate,include_bytes!("m33_probe.ndjson"),&[NamePart::Str("M33Probe".into()),NamePart::Str("natOrdinary".into())])?;',
'''let (expected,name,want):(&[u8],&str,usize)=if term {
        (include_bytes!("m34_term.ndjson"),"termOrdinary",14)
    } else {
        (include_bytes!("m34_form.ndjson"),"formOrdinary",22)
    };
    let plan=session.partition(candidate,expected,&[NamePart::Str("M34Probe".into()),NamePart::Str(name.into())])?;''')
once("FixedLoader::from_partition(&plan)?","FixedLoader::from_partition(&plan,want)?")
once("registered.len(),8","registered.len(),want+1")
once('println!("accepted and registered NEW direct theorem through exact target-only authority and actual restricted NBE loader; 8 entries");','println!("accepted and registered NEW direct theorem through exact authenticated fixture and actual restricted NBE loader; {} entries",want+1);')
once('if args.len()!=2 {','if args.len()!=3 || !matches!(args[1].as_str(),"term"|"form") {')
once('std::fs::read(&args[1])','std::fs::read(&args[2])')
once("real_check(&candidate)","real_check(&candidate,args[1]==\"term\")")
(ex/"m34_probe_worker.rs").write_text(s,encoding="utf-8")
for a,b in [("Term.ndjson","m34_term.ndjson"),("Form.ndjson","m34_form.ndjson")]:
 (ex/b).write_bytes((p/a).read_bytes())
