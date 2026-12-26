import hashlib, json, re, subprocess, sys
from pathlib import Path
w,p=map(Path,sys.argv[1:3])
tag="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
d="engines/slean-kernel/src/nbe/"
wanted={"check.rs":["check_v","check_node","check_app_v","check_app_shown","check_arg_v"],"bind.rs":["lambda_type_in","lambda_type","pi_type_in","pi_type"],"conv.rs":["def_eq","def_eq_miss","quick_shapes","binding_open","def_eq_app","def_eq_args"],"decl.rs":["check_header","check_value"],"infer.rs":["const_use","const_type","local_type"],"terms.rs":["lambda_type_term"],"eval.rs":["bind_pi"]}
# Extract exact whole tagged source files (including callers/nearby contracts), plus modified-source hashes.
source={}; hits={}
for name,fn in wanted.items():
    raw=subprocess.check_output(["git","-C",str(w),"show",tag+":"+d+name]); text=raw.decode()
    source[name]={"tagSha256":hashlib.sha256(raw).hexdigest(),"workingSha256":hashlib.sha256((w/d/name).read_bytes()).hexdigest()}
    (p/("Tagged-"+name)).write_bytes(raw)
    for k in fn:
        a=[i+1 for i,l in enumerate(text.splitlines()) if re.search(r"\bfn\s+"+k+r"\b",l)]
        if a:hits[k]=[name,a]
for name in ["trace23.rs","check.rs","bind.rs","conv.rs","decl.rs"]:
    (p/("Instrumented-"+name)).write_bytes((w/d/name).read_bytes())
(p/"SourceTie.json").write_text(json.dumps({"tag":tag,"files":source,"anchors":hits},indent=2),encoding="utf-8")
