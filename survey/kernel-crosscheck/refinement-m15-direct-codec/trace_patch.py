from pathlib import Path
p=Path("engines/slean-kernel/examples/m16_fixed_loader.rs");s=p.read_text("utf-8-sig")
s=s.replace("native: Cell<bool>,","native: Cell<bool>,\n    events: RefCell<Vec<String>>,")
s=s.replace("fn research_optional_probe(&self, name:Option<NameId>){self.probe.set(name)}","""fn research_optional_probe(&self, name:Option<NameId>){
        self.events.borrow_mut().push(match name {Some(n)=>format!("P {}",n.0),None=>"P -".into()});
        self.probe.set(name)
    }""")
s=s.replace("if Some(name)!=self.target {let _=self.fail(name);}","self.events.borrow_mut().push(format!(\"M {}\",name.0));\n        if Some(name)!=self.target {let _=self.fail(name);}")
s=s.replace("self.loads.set(self.loads.get()+1);","self.events.borrow_mut().push(format!(\"L {}\",name.0));\n        self.loads.set(self.loads.get()+1);")
s=s.replace("self.values.set(self.values.get()+1);","self.events.borrow_mut().push(format!(\"V {}\",name.0));\n        self.values.set(self.values.get()+1);")
s=s.replace("self.native.set(true);","self.events.borrow_mut().push(\"N\".into());\n        self.native.set(true);")
needle='    println!("accepted and registered exact fixed direct theorem through actual restricted NBE loader; 156 entries");'
assert s.count(needle)==1
s=s.replace(needle,needle+'''
    // Reproducible exact source-worker event trace, independently replayed by
    // stock Lean against the source-shaped authority policy.
    println!("TRACE START");
    println!("T {}",plan.target().0);
    let mut auth:Vec<_>=l.stock.values().collect();
    auth.sort_by_key(|c|c.name().0);
    for c in auth {
        let has=c.value().is_some_and(|v|v!=ExprId::NONE);
        println!("A {} {}",c.name().0,if has {1}else{0});
    }
    for event in l.events.borrow().iter(){println!("{event}")}
    println!("TRACE END");
''')
p.write_text(s,"utf-8")

