"""Fail closed on any change to exact prototype and recognized Rust body; narrow extraction only."""
import hashlib,re,sys,subprocess
from pathlib import Path
if not __debug__: raise RuntimeError("assertions required")
root=Path(sys.argv[1]); out=Path(sys.argv[2])
def read(rel,expected):
    b=(root/rel).read_bytes().replace(b"\r\n",b"\n")
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()==expected,rel
    return b.decode()
r=read("engines/slean-term/src/local.rs","1b37e7c20d2aca3f1685e7e972d33e166663a1a8")
d=read("engines/slean-kernel/src/nbe/decl.rs","4af3425b11adb9d4392a55999609a3340d93f5ff")
n=read("engines/slean-term/src/node.rs","91f7e81c9adc09ae543dedbd69a9ffa958820ea4")
s=read("engines/slean-term/src/store.rs","db42e6c885c6e9c50387efe40a4785c78773529d")
c=read("engines/slean-term/src/chunked.rs","027719f55832fe4603afcfd3ef8ed448a1fb824d")
assert "if self.st.checked_zero_level(l, 128) != Some(true) {" in d
def tok(x):return re.sub(r"\s+","",re.sub(r"//[^\n]*","",x))
def body(text,sig):
    a=text.index("{",text.index(sig));b=a+1;k=1
    while k:
        k+=(text[b]=="{")-(text[b]=="}");b+=1
    return tok(text[a+1:b-1])
assert body(r,"pub fn checked_zero_level(&self, l: LevelId, fuel: u32)") == tok("""
if fuel == 0 { return None; }
let node = if l.0 & LOCAL_BIT != 0 { self.levels.get(local_index(l.0))? }
else { if l.0 >= self.base.data.len(crate::store::K_LEVEL) { return None; }
self.base.data.levels.try_get(l.0)? };
match node.kind {
LevelKind::Hole => None,
LevelKind::Zero => Some(true),
LevelKind::Succ => { self.checked_zero_level(LevelId(node.a), fuel - 1)?; Some(false) }
LevelKind::Max => { let a = self.checked_zero_level(LevelId(node.a), fuel - 1)?;
let b = self.checked_zero_level(LevelId(node.b), fuel - 1)?; Some(a && b) }
LevelKind::IMax => { self.checked_zero_level(LevelId(node.a), fuel - 1)?;
self.checked_zero_level(LevelId(node.b), fuel - 1) }
LevelKind::Param | LevelKind::MVar => Some(false),
}
""")
assert body(s,"pub(crate) fn len(&self, kind: usize) -> u32")=="self.next[kind].load(Ordering::Acquire)"
# Recognize exact safe-API boundary but do not model underlying raw pointer provenance.
assert body(c,"pub(crate) fn try_get(&self, i: u32) -> Option<&T>")==tok("""
let c = self.chunks.get((i >> CHUNK_BITS) as usize)?.load(Ordering::Acquire);
if c.is_null() { return None; }
Some(unsafe { &*c.add((i & CHUNK_MASK) as usize) })
""")
out.write_text("""import Extracted
namespace KernelLevels.SourceGuard.Extracted
namespace Prototype
-- Source local/base dispatch plus base allocation watermark and Option pointer-read model.
def readBounded (s : Arena) (baseLen : UInt32) (i : Nat) : Option Row :=
  if i >= 4294967296 then none else
  let u := UInt32.ofNat i
  if (u &&& 2147483648) != 0 then s.overlay[(u &&& 2147483647).toNat]?
  else if u >= baseLen then none else getBase s u
-- Exact specialized sequential model of the prototype's checked_zero_level.
-- Reads supplied by readBounded; fuel counts depth, not aggregate calls.
def checkedZero (read : Nat → Option Row) : Nat → Nat → Option Bool
  | 0, _ => none
  | f+1,i => do
    let row ← read i
    match row.kind with
    | .hole => none
    | .zero => some true
    | .succ => do
      let _ ← checkedZero read f row.a.toNat
      some false
    | .max => do
      let a ← checkedZero read f row.a.toNat
      let b ← checkedZero read f row.b.toNat
      some (a && b)
    | .imax => do
      let _ ← checkedZero read f row.a.toNat
      checkedZero read f row.b.toNat
    | .param | .mvar => some false
def theoremGate (s : Arena) (baseLen : UInt32) (i : Nat) : Bool :=
  checkedZero (readBounded s baseLen) 128 i == some true
end Prototype
end KernelLevels.SourceGuard.Extracted
""",encoding="utf8")
print("Exact prototype source pins and guard body verified; generated bounded arena validation and integrated theoremGate.")