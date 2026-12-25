import hashlib,re,subprocess,sys,json,posixpath
from pathlib import Path
repo=Path(sys.argv[1])
out=Path(sys.argv[2])
commit=subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
assert commit=="a4a914958b8daf0f66f02625f6a7455b61d6ac00",commit
base="engines/slean-kernel/src/nbe/"
names=["eval.rs","mod.rs","arena.rs","../level.rs","value.rs"]
files={}
for name in names:
    actual=(repo/base/name).read_bytes()
    git=subprocess.check_output(["git","-C",str(repo),"show",f"{commit}:{posixpath.normpath(base+name)}"])
    assert actual.replace(b"\r\n",b"\n")==git.replace(b"\r\n",b"\n"),name
    files[name]=git.decode("utf-8")
def section(file,start,end):
    s=files[file]
    i=s.index(start)
    j=s.index(end,i+len(start)) if end else len(s)
    return s[i:j]
blocks={
 "eval_node":section("eval.rs","pub(super) fn eval_node(","    /// A miss of"),
 "eval_slow":section("eval.rs","fn eval_slow(","    /// ["),
 "wide":section("eval.rs","fn eval_app_wide(","    #[allow(clippy::indexing_slicing)]"),
 "eval_miss":section("eval.rs","fn eval_miss(","    /// The closure of"),
 "mk_sort":section("mod.rs","fn mk_sort(","    fn mk_nat("),
 "mk_apps":section("mod.rs","fn mk_apps(","    /// ["),
 "short":section("mod.rs","fn mk_short_spine(","    /// ["),
 "long":section("mod.rs","fn mk_long_spine(","    /// The application"),
 "part":section("mod.rs","fn mk_part(","    /// The application of"),
 "spine":section("mod.rs","fn mk_spine(","    #[inline(never)]"),
 "own":section("mod.rs","const SPINE_PART:","/// The most binders"),
 "empty":section("arena.rs","impl EnvId {","/// The value nodes"),
 "subst_level":section("mod.rs","fn subst_level(","    fn subst_levels("),
 "subst_levels":section("mod.rs","fn subst_levels(","    fn level_equiv("),
 "instantiate":section("../level.rs","fn instantiate_level(","    fn "),
 "sub_id":section("value.rs","impl Sub {","/// The kind of a value"),
}
checks={
"eval_node":["if n.is_closed() { EnvId::EMPTY } else { env }","c.0 == e.0 && c.1 == sub.0","c.0 == e.0 && c.1 == env.0 && c.2 == sub.0","self.eval_slow(e, n, env, sub, slot)"],
"eval_slow":["self.eval_memo.get(&(e.0, env.0, sub.0))","let v = self.eval_miss(e, n, env, sub)?;","self.eval_memo.insert((e.0, env.0, sub.0), v)","self.eval_open[slot] = (e.0, env.0, sub.0, v.0)"],
"wide":["args.push(fnode.app_arg());","f = fnode.app_fn();","self.eval(f, env, sub)?","args.iter().rev()","self.eval(a, env, sub)?","self.mk_apps(fv, &vs)"],
"eval_miss":["Shape::Sort(l)","self.subst_level(sub, l)","self.mk_sort(l)","Shape::Const(c, ls)","self.ensure_const(c)?","self.subst_levels(sub, ls)","self.mk_const(c, ls)","Shape::App(..)","if k == SPINE","return self.eval_app_wide(e, env, sub);","args[k] = fnode.app_arg()","self.eval(args[k - 1 - i], env, sub)?","self.mk_apps(fv, &vs[..k])","Shape::NatSmall(v) => self.mk_nat_small(v)","Shape::NatBig(id)","self.st.nat(id).clone()","self.mk_nat(v)"],
"mk_sort":["Node::new(Tag::Sort, false, l.0, 0, 0, 0)","Node::new(Tag::Const, false, c.0, ls.0, 0, 0)","Node::new(Tag::Nat, false, v as u32, (v >> 32) as u32, 0, 0)"],
"mk_apps":["if args.is_empty()","return f","of + args.len() > SPINE_PART as usize","self.mk_long_spine(f, args)","self.mk_short_spine(f, &n, args)"],
"short":["n.tag != Tag::App","return self.mk_spine(f, args)","V::of_field(n.a), n.b as usize, n.c as usize","s[..m] == spine[lo..lo + m] && s[m..] == *args","self.spine.extend_from_within(lo..lo + m)","push_spine(&mut self.spine, args)","Node::new(Tag::App, open, head.0, start, len as u32, h32)"],
"long":["while !args.is_empty()","SPINE_PART - of % SPINE_PART","args.split_at(args.len().min(room as usize))","if of < SPINE_PART","self.mk_short_spine(f, &n, now)","self.mk_part(f, &n, now)","args = later"],
"part":["n.c % SPINE_PART","let before = if m == 0 { f } else { self.spine[lo - 1] }","self.number_of(n.c as usize + args.len())","spine[c.b as usize - 1] == before","s[..m] == spine[lo..lo + m]","s[m..] == *args","self.spine.push(before)","self.spine.extend_from_within(lo..lo + m)","push_spine(&mut self.spine, args)"],
"spine":["n.tag == Tag::App","n.a == head.0","n.c as usize == args.len()","spine[n.b as usize..(n.b + n.c) as usize] == *args"],
"own":["(n - 1) % SPINE_PART + 1"],
"empty":["pub const EMPTY: EnvId = EnvId(0, SEALED);"],
 "subst_level":["sub == Sub::ID","!self.st.level(l).has_param()","let (ps, vs) = &self.sub_args[sub.0 as usize]","position(|&q| q == p)","unwrap_or(l)","crate::level::LevelOps::instantiate_level(&mut self.st, l, &ps, &vs, false)"],
 "subst_levels":["sub == Sub::ID || ls == LevelsId::EMPTY","self.sub_levels.get(&(sub.0, ls))","self.subst_level(sub, l)"],
 "instantiate":["if !n.has_param()","ps.iter().position(|&q| q == p)","Some(i) if i < ls.len() => ls[i]","_ => l"],
 "sub_id":["pub const ID: Sub = Sub(0);"],
}
for k, needles in checks.items():
    for needle in needles:
        assert needle in blocks[k],(k,needle)
part=int(re.search(r"const SPINE_PART: u32 = (\d+);",blocks["own"]).group(1))
short=int(re.search(r"const SPINE: usize = (\d+);",blocks["eval_miss"]).group(1))
wide=int(re.search(r"const WIDE: usize = (\d+);",files["eval.rs"]).group(1))
empty=int(re.search(r"EnvId\((\d+), SEALED\)",blocks["empty"]).group(1))
info={"commit":commit,"files":{k:hashlib.sha256(v.encode()).hexdigest() for k,v in files.items()},"blocks":{k:hashlib.sha256(v.encode()).hexdigest() for k,v in blocks.items()},"checks":checks,"spinePart":part,"spineFixed":short,"spineWide":wide,"emptyEnv":empty}
(out/"SourcePins.json").write_text(json.dumps(info,indent=2),encoding="utf-8")
(out/"SourceExtracts.txt").write_text("\n".join(f"===== {k} =====\n{v}" for k,v in blocks.items()),encoding="utf-8")
(out/"PinnedSource.lean").write_text(f"namespace NativeSource\nabbrev spinePart : Nat := {part}\nabbrev fixedSpine : Nat := {short}\nabbrev wideSpine : Nat := {wide}\nabbrev emptyEnv : Nat := {empty}\nend NativeSource\n",encoding="utf-8")
print(f"tagged source {commit}; {len(blocks)} exact blocks, {sum(map(len,checks.values()))} anchors; SPINE_PART={part}, fixed={short}, wide={wide}, empty={empty}")