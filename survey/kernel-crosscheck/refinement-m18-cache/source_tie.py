from pathlib import Path
import subprocess,sys,hashlib,json
root=Path(sys.argv[1]); assert subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()=="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
# Hash upstream blobs and verify precise source arithmetic & transition anchors.
anchors={
"engines/slean-kernel/src/nbe/mod.rs":[
"Shape::BVar(i) => 1u64 << i,",
"Shape::App(f, a) => self.support(f)? | self.support(a)?,",
"Shape::Lam(t, b) | Shape::Pi(t, b) => self.support(t)? | self.support(b)? >> 1,",
"self.support(t)? | self.support(v)? | self.support(b)? >> 1",
"Shape::Proj(_, x) | Shape::MData(_, x) => self.support(x)?,",
"if self.slots.len() < len / 4 {",
"self.slots.push(slot as u32);",
"self.full = true;",
"table.iter_mut().for_each(empty);",
"empty(&mut table[s as usize]);",
"self.slots.clear();",
"self.full = false;",
"self.dirty[D_EVAL_OPEN].clear(&mut self.eval_open[..], |e| e.0 = u32::MAX);",
"self.dirty[D_EVAL_CLOSED].clear(&mut self.eval_closed[..], |e| e.0 = u32::MAX);",
"self.dirty[D_INST].clear(&mut self.inst_cache[..], |e| e.0 = u32::MAX);",
"self.eval_memo.reset(keep / 2);","self.deq_memo.reset(keep / 2);"
],
"engines/slean-kernel/src/nbe/eval.rs":[
"let env = if n.is_closed() { EnvId::EMPTY } else { env };",
"if c.0 == e.0 && c.1 == sub.0 {",
"if c.0 == e.0 && c.1 == env.0 && c.2 == sub.0 {",
"self.eval_memo.insert((e.0, env.0, sub.0), v);",
"self.eval_closed[slot] = (e.0, sub.0, v.0);",
"self.eval_open[slot] = (e.0, env.0, sub.0, v.0);",
"if c.0 == clo.0 && c.1 == x.0 {",
"self.inst_cache[slot] = (clo.0, x.0, r.0);"
],
"engines/slean-kernel/src/nbe/conv.rs":[
"if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) }",
"self.deq_memo.contains_key(&pair(kt, ks))",
"let r = self.def_eq_core_in(t, s, true)?;",
"if r {\n            self.deq_memo.insert(pair(kt, ks), ());"
],
"engines/slean-term/src/node.rs":[
"let lbr = i.saturating_add(1);",
"let lbr = nt.wider(nv).max(lbr_under(nb.loose_bvar_range()));",
"let lbr = nt.loose_bvar_range().max(lbr_under(nb.loose_bvar_range()));",
"let sup = nt.support_for_parent() | support_under(nb.support_for_parent());",
"let lbr = nf.wider(na);",
"let sup = nf.support_for_parent() | na.support_for_parent();"
],
}
pins={}
for name,needles in anchors.items():
 raw=subprocess.check_output(["git","-C",str(root),"show","HEAD:"+name]);text=raw.decode()
 for needle in needles:assert needle in text,(name,needle)
 pins[name]=hashlib.sha256(raw).hexdigest()
# These are exact source call sites added in M18 research, not in shipped tag.
calls={
"engines/slean-kernel/src/nbe/eval.rs":["verified_policy::eval_closed_hit","verified_policy::eval_open_hit","verified_policy::inst_hit"],
"engines/slean-kernel/src/nbe/conv.rs":["verified_policy::deq_pair"],
"engines/slean-kernel/src/nbe/same.rs":["if self.loading.is_some_and(|l| l.loader().research_exact_value_keys()) { return Ok(v); }"],
"engines/slean-kernel/src/loader.rs":["fn research_exact_value_keys(&self) -> bool { false }"],
"engines/slean-kernel/examples/m18_exact_cache.rs":["fn research_exact_value_keys(&self) -> bool { true }","audit_frozen_support(&plan.export().store)?;"],
}
for name,needles in calls.items():
 text=(root/name).read_text("utf-8-sig")
 for needle in needles:assert needle in text,(name,needle)
print("Exact upstream pin and source operation anchors checked:",len(anchors),"files;",len(calls),"research call sites")
Path("SourcePins.json").write_text(json.dumps(pins,indent=2)+"\n")

