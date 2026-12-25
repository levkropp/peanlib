import difflib,sys
from pathlib import Path
old,new,out=map(Path,sys.argv[1:4])
rels=["engines/slean-kernel/src/nbe/eval.rs","engines/slean-kernel/src/nbe/trace23.rs"]
ds=[]
for rel in rels:
    a=(old/rel).read_text(encoding="utf-8").splitlines(keepends=True)
    b=(new/rel).read_text(encoding="utf-8").splitlines(keepends=True)
    ds.extend(difflib.unified_diff(a,b,fromfile="a/"+rel,tofile="b/"+rel))
out.write_text("".join(ds),encoding="utf-8",newline="\n")