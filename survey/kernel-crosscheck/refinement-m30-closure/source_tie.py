import hashlib,json,re,subprocess,sys
from pathlib import Path
repo,out=map(Path,sys.argv[1:3])
commit=subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
assert commit=="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
base="engines/slean-kernel/src/nbe/"
names=["eval.rs","mod.rs","value.rs","locals.rs"]
files={}
for name in names:
    g=subprocess.check_output(["git","-C",str(repo),"show",f"{commit}:{base}{name}"])
    assert (repo/base/name).read_bytes().replace(b"\r\n",b"\n")==g.replace(b"\r\n",b"\n")
    files[name]=g.decode()
def sec(name,start,end):
    s=files[name];i=s.index(start);j=s.index(end,i+len(start));return s[i:j]
blocks={
"read":sec("eval.rs","fn read(&self, env:","    /// ["),
"eval_miss":sec("eval.rs","fn eval_miss(","    /// The closure"),
"inst":sec("eval.rs","pub(super) fn inst(","    /// The domain"),
"dom":sec("eval.rs","pub(super) fn dom(","    /// Whether the body"),
"env_get":sec("mod.rs","fn env_get(","    /// The loose"),
"support":sec("mod.rs","fn support_by_parts(","    /// The environment a closure"),
"closure":sec("mod.rs","pub(super) fn closure_env(","    /// Whether"),
"trim":sec("mod.rs","pub(super) fn trim_node(","    ///"),
"sparse":sec("mod.rs","fn sparse_get(","    /// The sparse frame"),
"env_node":sec("value.rs","pub(crate) struct EnvNode","/// A local declaration"),
"locals":sec("locals.rs","pub(super) fn add(","    /// Gives variable")
}
checks={
"read":["self.env_get(env, i)?","if v == self.w.unread","return Self::no_term()"],
"eval_miss":["Shape::BVar(i) => self.read(env, i)?","Shape::Lam(..)","self.closure_env(env, e, n)?","self.intern(Node::new(Tag::Lam, open, e.0, env.0, sub.0, 0))","Shape::Pi(t, _)","let d = self.eval(t, env, sub)?","self.intern(Node::new(Tag::Pi, open, e.0, env.0, sub.0, d.0))"],
"inst":["c.0 == clo.0 && c.1 == x.0","if n.tag == Tag::PiTyped","self.push(EnvId::of_field(n.b), x)?","self.ex(ExprId(n.a)).binder_body()","self.eval(body, env, Sub(n.c))?","self.inst_cache[slot] = (clo.0, x.0, r.0)"],
"dom":["Tag::Pi | Tag::PiTyped => Ok(V::of_field(n.d))","self.ex(ExprId(n.a)).binder_type()","self.eval(t, EnvId::of_field(n.b), Sub(n.c))"],
"env_get":["if !n.frame","if k < u32::from(n.depth)","n.run[(k - 1) as usize]","k -= u32::from(n.depth)","e = n.base","if !n.sparse && k < n.own()","self.frame_vals.at((n.head.0 + k) as usize)","if k >= n.len","self.sparse_get(n, k)","let (to, past) = n.skip()","(k - past, to)","(k - n.own(), n.tail)"],
"support":["Shape::BVar(i) => 1u64 << i","Shape::App(f, a) => self.support(f)? | self.support(a)?","Shape::Lam(t, b) | Shape::Pi(t, b) => self.support(t)? | self.support(b)? >> 1"],
"closure":["self.trim_node(env, e, n)?","let open = self.envs[kept.0 as usize].open","return Ok((kept, self.reads_open(env, e, n)))"],
"trim":["if n.is_closed()","return Ok(EnvId::EMPTY)","self.support_node(e, n)","self.trim_wide(env, e, k)","if n0.len == k && mask == full","ce == env.0 && cm == mask","if n0.len < k","let unread = self.w.unread"],
"sparse":["let at = n.len - 1 - k","let (w, b) = ((at / 64) as usize, at % 64)","words[..w].iter().map(|x| x.count_ones()).sum()","(word & ((1u64 << b) - 1)).count_ones()","self.frame_vals[(n.head.0 + rank) as usize]","_ => self.w.unread"],
"env_node":["self.base.0","EnvId::of_field(self.run[0].0), self.run[1].0"],
"locals":["self.all.push(LocalDecl","self.open.push(x)","let last = self.open.pop()","&self.open"]
}
for k,ls in checks.items():
    for needle in ls:assert needle in blocks[k],(k,needle)
rn=int(re.search(r"const ENV_RUN: usize = (\d+);",files["mod.rs"]).group(1))
meta={"commit":commit,"files":{k:hashlib.sha256(v.encode()).hexdigest() for k,v in files.items()},"blocks":{k:hashlib.sha256(v.encode()).hexdigest() for k,v in blocks.items()},"checks":checks,"envRun":rn}
(out/"SourcePins.json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
(out/"SourceExtracts.txt").write_text("\n".join(f"===== {k} =====\n{v}" for k,v in blocks.items()),encoding="utf-8")
(out/"ClosureSource.lean").write_text(f"namespace ClosureSource\nabbrev envRun : Nat := {rn}\nend ClosureSource\n",encoding="utf-8")
print(commit,len(blocks),sum(map(len,checks.values())),f"ENV_RUN={rn}")