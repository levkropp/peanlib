from pathlib import Path
p=Path("engines/slean-term/src/idtable.rs");s=p.read_text("utf-8-sig")
old="""        let slots = &self.slots[..];
        let mask = slots.len() - 1;
        let mut i = Self::home(mask, h32);
        loop {
            let [id1, h] = slots[i];
            if id1 == 0 {
                return Err(i);
            }
            if h == h32 && eq(id1 - 1) {
                return Ok(id1 - 1);
            }
            i = (i + 1) & mask;
        }"""
new="""        let slots = &self.slots[..];
        assert!(!slots.is_empty() && slots.len().is_power_of_two());
        let mask = slots.len() - 1;
        let mut i = Self::home(mask, h32);
        for _ in 0..slots.len() {
            let [id1, h] = slots[i];
            if id1 == 0 {
                return Err(i);
            }
            if h == h32 && eq(id1 - 1) {
                return Ok(id1 - 1);
            }
            i = (i + 1) & mask;
        }
        panic!("hash-cons probe exhausted: no vacant slot or exact descriptor");"""
assert s.count(old)==1
s=s.replace(old,new)
s=s.replace("debug_assert_eq!(self.slots[slot][0], 0);","assert_eq!(self.slots[slot][0], 0);")
s=s.replace("self.write(slot, [id + 1, h32]);","self.write(slot, [id.checked_add(1).expect(\"id sentinel overflow\"), h32]);")
old="""        let mask = self.slots.len() - 1;
        let mut i = Self::home(mask, h32);
        while self.slots[i][0] != 0 {
            i = (i + 1) & mask;
        }
        self.write(i, [id + 1, h32]);"""
new="""        assert!(!self.slots.is_empty() && self.slots.len().is_power_of_two());
        let mask = self.slots.len() - 1;
        let mut i = Self::home(mask, h32);
        for _ in 0..self.slots.len() {
            if self.slots[i][0] == 0 {break}
            i = (i + 1) & mask;
        }
        assert_eq!(self.slots[i][0],0,"hash-cons insertion exhausted");
        self.write(i, [id.checked_add(1).expect("id sentinel overflow"), h32]);"""
assert s.count(old)==1;s=s.replace(old,new)
old="""                while slots[i][0] != 0 {
                    i = (i + 1) & mask;
                }
                slots[i] = s;"""
new="""                for _ in 0..slots.len() {
                    if slots[i][0]==0 {break}
                    i = (i + 1) & mask;
                }
                assert_eq!(slots[i][0],0,"hash-cons grow exhausted");
                slots[i] = s;"""
assert s.count(old)==1;s=s.replace(old,new)
p.write_text(s,"utf8")
# targeted synthetic collision test actual IdTable, force same hash and distinguish by exact descriptor.
p=Path("engines/slean-kernel/examples/m20_exact_overlay.rs");s=p.read_text("utf-8-sig")
needle='    println!("synthetic overlay distinct binder names, repeat identity, arena growth, clear/new readback passed");'
assert s.count(needle)==1
s=s.replace(needle,needle+'''
    let mut table=IdTable::with_capacity(0);
    let mut descriptors:Vec<u64>=Vec::new();
    for d in 0..1000u64 {
        let slot=table.find_or_vacant(7,|i|descriptors[i as usize]==d).unwrap_err();
        let i=descriptors.len() as u32;descriptors.push(d);table.insert_at(slot,7,i);
    }
    for d in 0..1000u64 {
        assert_eq!(table.find_or_vacant(7,|i|descriptors[i as usize]==d),Ok(d as u32));
    }
    assert!(table.find_or_vacant(7,|i|descriptors[i as usize]==9999).is_err());
    println!("actual IdTable 1000 forced-hash collisions and growth preserved exact identity");
''')
p.write_text(s,"utf8")

