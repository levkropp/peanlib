"""Verify independent Lean .olean.server declaration ranges against v2 admissions.
The Lean audit checks owning module and actual ConstantInfo theorem kind.
This checker enforces complete exact source location matching and no missing rows.
"""
from pathlib import Path
import argparse,json,collections,hashlib,gzip
p=argparse.ArgumentParser();p.add_argument("admissions",type=Path);p.add_argument("results",type=Path);p.add_argument("--input",type=Path);p.add_argument("--summary",type=Path);a=p.parse_args()
admissions=json.loads(a.admissions.read_text(encoding="utf8"))
expected={r["source"]:[r["source"],r["module"],r["category"],r["source_line"],r["reference_definition"][1],r["private"]] for r in admissions}
assert len(expected)==len(admissions)
if a.input:
    a.input.write_text(json.dumps(list(expected.values()),ensure_ascii=False,separators=(",",":")),encoding="utf8")
if a.results.suffix==".gz":
    data=gzip.open(a.results,"rb").read()
else:data=a.results.read_bytes()
rows=json.loads(data);assert len(rows)==len(expected)
seen=set();counts=collections.defaultdict(collections.Counter)
for row in rows:
    name,module,category,line,col,priv,actual,server=row
    assert name not in seen;seen.add(name)
    assert expected[name]==row[:6],name
    assert actual is not None and server is not None,name
    assert actual[:2]==[line,col] and server[:2]==[line,col],name
    c=counts[category];c["actual_theorem_own_module"]+=1;c["findDeclarationRanges_exact_line_col"]+=1;c["server_extension_exact_line_col"]+=1;c["private"]+=priv
assert seen==set(expected)
report={"admissions_sha256":hashlib.sha256(a.admissions.read_bytes()).hexdigest(),"raw_range_results_sha256":hashlib.sha256(data).hexdigest(),"verified_count":len(seen),"counts":counts}
print(json.dumps(report,indent=2))
if a.summary:a.summary.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
