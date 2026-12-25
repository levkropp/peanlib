from pathlib import Path
import subprocess,sys,hashlib,json,re
root=Path(sys.argv[1]); assert subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()=="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
anchors={
"engines/slean-term/src/ids.rs":["pub const LOCAL_BIT: u32 = 1 << 31;","self.0 & LOCAL_BIT != 0","(self.0 & !LOCAL_BIT) as usize"],
"engines/slean-term/src/local.rs":["assert!(i < LOCAL_BIT as usize - 1,","i as u32 | LOCAL_BIT","node.children_are_base(cold)","exprs[i as usize].same(|| colds[i as usize], &node, cold)","self.expr_idx.insert_at(slot, h, id & !LOCAL_BIT)","self.exprs.clear();","self.colds.clear();","self.expr_idx.clear();"],
"engines/slean-term/src/idtable.rs":["let [id1, h] = slots[i];","if id1 == 0 {","if h == h32 && eq(id1 - 1) {","i = (i + 1) & mask;","self.write(slot, [id + 1, h32]);"],
"engines/slean-kernel/src/nbe/mod.rs":[".find_or_vacant(h32, |id| vals[id as usize] == n)","let v = self.vals.push(n);","self.memo.push(Memo::EMPTY);","self.val_index.insert_at(slot, h32, v.0);","n.head == v && n.tail == env && !n.frame","self.frame_vals.extend(vals.iter().rev().copied());","n.len - 1 - k","let rank = before + (word & ((1u64 << b) - 1)).count_ones();","self.frame_vals[(n.head.0 + rank) as usize]"],
"engines/slean-kernel/src/nbe/arena.rs":["unsafe { *self.0.get_unchecked(v.0 as usize) }","unsafe { self.0.get_unchecked(v.0 as usize) }","unsafe { self.0.get_unchecked_mut(v.0 as usize) }","unsafe { self.0.get_unchecked(e.0 as usize) }","unsafe { *self.0.get_unchecked(at) }"]
}
pins={}
for p,needles in anchors.items():
 raw=subprocess.check_output(["git","-C",str(root),"show","HEAD:"+p]);s=raw.decode()
 for n in needles:assert n in s,(p,n)
 pins[p]=hashlib.sha256(raw).hexdigest()
checks={
"engines/slean-kernel/src/lib.rs":["#![forbid(unsafe_code)]"],
"engines/slean-kernel/src/nbe/arena.rs":["self.0[v.0 as usize]","&mut self.0[v.0 as usize]","&self.0[e.0 as usize]","self.0[at]"],
"engines/slean-term/src/local.rs":["assert_eq!(self.name_view(checked_id),v","assert_eq!(self.level_view(checked_id),v","assert_eq!(self.expr_view(checked_id),v","assert_eq!(self.levels(checked_id),ls"],
"engines/slean-term/src/idtable.rs":["for _ in 0..slots.len()","id.checked_add(1).expect(\"id sentinel overflow\")"],
"engines/slean-kernel/src/nbe/mod.rs":["assert_eq!(self.node(checked),n","application argument identity","environment push identity","framed tail identity","research_env_get_slow","fast environment readback mismatch","closure trimmed a read variable","closure free-variable flag mismatch"],
}
for p,needles in checks.items():
 s=(root/p).read_text("utf-8-sig")
 for n in needles:assert n in s,(p,n)
 if p.endswith("arena.rs"):assert not re.search(r"unsafe\s*\{",s)
print("M20 exact source anchors and added checked readback guard call sites verified")
Path("SourcePins.json").write_text(json.dumps(pins,indent=2)+"\n")

