"""Deliberately tiny fail-closed extractor for pinned Rust guard path.
No claim of general Rust semantics; accepted grammar only. Verify exact whole-source Git blob IDs.
Output is generated deterministically from branch tokens, not an independently handwritten test model.
"""
from pathlib import Path
import hashlib,re,sys
if not __debug__: raise RuntimeError("Extraction with Python assertions disabled is forbidden")
root=Path(sys.argv[1])
out=Path(sys.argv[2])
pins={
"engines/slean-kernel/src/level.rs":"f35e5ceb66c9af8a1af7100d816167ab13e49a68",
"engines/slean-term/src/node.rs":"91f7e81c9adc09ae543dedbd69a9ffa958820ea4",
"engines/slean-term/src/terms.rs":"0ced1232a25b0664dd673fb79241434d625131a9",
"engines/slean-term/src/local.rs":"69e1b1c360d54f41e5e98254fc9e919fa22170e6",
"engines/slean-term/src/ids.rs":"e643a8ad850deb3b8b1070a052a73acbe0055a5e",
"engines/slean-term/src/chunked.rs":"027719f55832fe4603afcfd3ef8ed448a1fb824d",
}
raw={}
for f,h in pins.items():
    b=(root/f).read_bytes().replace(b"\r\n",b"\n")
    actual=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()
    assert actual==h,(f,actual,h)
    raw[Path(f).name]=b.decode()
def toks(s):
    s=re.sub(r"//[^\n]*","",s)
    return re.sub(r"\s+","",s)
def body(f,signature):
    text=raw[f]
    at=text.index(signature)
    start=text.index("{",at); n=1; end=start+1
    while n:
        n+=(text[end]=="{")-(text[end]=="}");end+=1
    return toks(text[start+1:end-1])
guard=body("level.rs","fn normalizes_to_zero(&self, l: LevelId) -> bool")
assert guard.startswith("matchself.level_view(l){") and guard.endswith("}")
arms=guard[len("matchself.level_view(l){"):-1].rstrip(",").split(",")
# commas in patterns require tiny delimiter-aware splitter
def splits(x):
    depth=0;a=0
    for k,c in enumerate(x):
        if c=="(":depth+=1
        if c==")":depth-=1
        if c=="," and depth==0:
            if k>a:yield x[a:k]
            a=k+1
    if a<len(x):yield x[a:]
view=body("node.rs","pub fn view(&self) -> LevelView")
assert view.startswith("matchself.kind{") and view.endswith("}")
kindmap={"Zero":"zero","Hole":"hole","Succ":"succ","Max":"max","IMax":"imax","Param":"param","MVar":"mvar"}
def patt(x,prefix):
    ms=re.fullmatch(prefix+r"::(\w+)(\(([^)]*)\))?",x)
    assert ms,x
    name=kindmap[ms[1]]
    args=[] if not ms[2] else ms[3].split(",")
    return "."+name+(" "+" ".join(args) if args else "")
def view_rhs(x):
    m=re.fullmatch(r"LevelView::(\w+)(\((.*)\))?",x);assert m,x
    vals=[]
    if m[2]:
        for v in splits(m[3]):
            a=re.fullmatch(r"(LevelId|NameId)\(self\.([ab])\)",v);assert a,v
            vals.append("row."+a[2]+".toNat")
    return "."+kindmap[m[1]]+(" "+" ".join(vals) if vals else "")
rows=[]
for arm in splits(view[len("matchself.kind{"):-1]):
    lhs,rhs=arm.split("=>")
    for p in lhs.split("|"):
        rows.append("  | "+patt(p,"LevelKind")+" => "+view_rhs(rhs))
assert len(rows)==7
# exact lookup bodies; recognized operations lowered to UInt32 bitwise/Option read.
assert body("terms.rs","fn level_view(&self, l: LevelId) -> LevelView")=="self.level(l).view()"
assert body("local.rs","fn level(&self, l: LevelId) -> &LevelNode")=="ifl.0&LOCAL_BIT!=0{&self.levels[local_index(l.0)]}else{self.base.data.levels.get(l.0)}"
assert body("local.rs","fn local_index(id: u32) -> usize")=="(id&!LOCAL_BIT)asusize"
assert body("chunked.rs","pub(crate) fn get(&self, i: u32) -> &T")=='letc=self.chunks[(i>>CHUNK_BITS)asusize].load(Ordering::Acquire);debug_assert!(!c.is_null(),"read of an unallocated slot {i}");unsafe{&*c.add((i&CHUNK_MASK)asusize)}'.replace(" ","")
assert "pubconstLOCAL_BIT:u32=1<<31;" in toks(raw["ids.rs"])
assert "pub(crate)constCHUNK_BITS:u32=16;" in toks(raw["chunked.rs"])
assert "pub(crate)constCHUNK_LEN:usize=1<<CHUNK_BITS;" in toks(raw["chunked.rs"])
assert "constCHUNK:usize=CHUNK_LEN;" in toks(raw["chunked.rs"])
assert "constCHUNK_MASK:u32=(CHUNKasu32)-1;" in toks(raw["chunked.rs"])
def guard_rhs(x):
    if x in ("true","false"):return "some "+x
    rec=r"self\.normalizes_to_zero\(([ab])\)"
    one=re.fullmatch(rec,x)
    if one:return "runZero fuel s "+one[1]
    two=re.fullmatch(rec+r"&&"+rec,x)
    assert two,x
    return "do if ← runZero fuel s "+two[1]+" then runZero fuel s "+two[2]+" else some false"
cases=[]
for arm in splits(guard[len("matchself.level_view(l){"):-1]):
    lhs,rhs=arm.split("=>")
    for p in lhs.split("|"):
        cases.append("    | some ("+patt(p,"LevelView")+") => "+guard_rhs(rhs))
assert len(cases)==6
header="""import SourceGuard
namespace KernelLevels.SourceGuard
namespace Extracted
inductive Kind where
  | hole | zero | succ | max | imax | param | mvar
  deriving DecidableEq
structure Row where
  kind : Kind
  a : UInt32
  b : UInt32
structure Arena where
  overlay : Array Row
  base : Array (Array Row)
-- Bounds and pointer-read success modeled by Option; no claim to establish actual pointer safety.
def getBase (s : Arena) (i : UInt32) : Option Row := do
  let chunk ← s.base[(i >>> 16).toNat]?
  chunk[(i &&& 65535).toNat]?
def getRow (s : Arena) (i : Nat) : Option Row :=
  if i >= 4294967296 then none else
  let u := UInt32.ofNat i
  if (u &&& 2147483648) != 0 then s.overlay[(u &&& 2147483647).toNat]?
  else getBase s u
def decodeRow (row : Row) : View := match row.kind with
"""
tail="""
def getView (s : Arena) (i : Nat) : Option View := (getRow s i).map decodeRow
def runZero : Nat → Arena → Nat → Option Bool
  | 0, _, _ => none
  | fuel+1, s, i => match getView s i with
"""
out.write_text(header+"\n".join(rows)+tail+"\n".join(cases)+"\n    | none => none\nend Extracted\nend KernelLevels.SourceGuard\n",encoding="utf-8")
print("Extracted 6 guard cases, 7 row decoder cases, pinned local/base routing. All 6 exact source blobs matched.")