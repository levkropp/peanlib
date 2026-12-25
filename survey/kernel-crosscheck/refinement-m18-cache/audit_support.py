from pathlib import Path
p=Path("engines/slean-kernel/examples/m18_exact_cache.rs");s=p.read_text("utf-8-sig")
needle="fn real_check(candidate:&[u8])->Result<(),String>{"
assert s.count(needle)==1
audit="""// Independent semantic read-set walk of actual Frozen nodes, not the
// optimized range/support computation. Validates concrete source metadata
// for this fixed arena. Does not validate newly generated overlay nodes.
fn audit_frozen_support(store:&Frozen)->Result<(),String>{
    let mut rows:HashMap<ExprId,HashSet<u32>>=HashMap::new();
    let mut pending=Vec::new();
    store.for_each_expr(|id,n|pending.push((id,n.clone())));
    let mut closed=0usize;let mut cached=0usize;let mut max_range=0u32;
    // Allocated rows are children-first in this fixed decoder. If not,
    // fail instead of fabricating metadata.
    for (id,n) in pending{
        let get=|e|rows.get(&e).cloned().ok_or("support child not read yet");
        let union=|mut a:HashSet<u32>,b:HashSet<u32>|{a.extend(b);a};
        let under=|s:HashSet<u32>|s.into_iter().filter_map(|i|i.checked_sub(1)).collect::<HashSet<u32>>();
        let read=match n.shape(){
            Shape::BVar(i)=>HashSet::from([i]),
            Shape::App(f,a)=>union(get(f)?,get(a)?),
            Shape::Lam(t,b)|Shape::Pi(t,b)=>union(get(t)?,under(get(b)?)),
            Shape::Let(t,v)=>union(union(get(t)?,get(v)?),under(get(store.let_body(id))?)),
            Shape::Proj(_,x)|Shape::MData(_,x)=>get(x)?,
            Shape::FVar(_)|Shape::MVar(_)=>return Err("forbidden source variable".into()),
            _=>HashSet::new(),
        };
        let r=read.iter().max().map_or(0,|i|i.saturating_add(1));
        if n.loose_bvar_range()!=r || n.is_closed()!=(r==0){return Err(format!("raw support range mismatch {id:?}"))}
        if let Some(m)=n.support_mask(){
            if read.iter().any(|i|*i>=32){return Err("mask overflow".into())}
            let expected=read.iter().fold(0u32,|m,i|m|(1u32<<i));
            if m!=expected {return Err(format!("raw support mask mismatch {id:?}"))}
            cached+=1;
        }
        closed+=usize::from(r==0);max_range=max_range.max(r);
        if rows.insert(id,read).is_some(){return Err("duplicate arena row".into())}
    }
    println!("frozen-support-audit allocated={} closed={} stored_exact_masks={} max_range={}",rows.len(),closed,cached,max_range);
    Ok(())
}
"""
s=s.replace(needle,audit+needle)
s=s.replace("let plan=session.partition(candidate,EXPECTED,&target)?;","let plan=session.partition(candidate,EXPECTED,&target)?;\n    audit_frozen_support(&plan.export().store)?;")
p.write_text(s,"utf8")

