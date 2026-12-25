import json,sys,hashlib,re
from pathlib import Path
from functools import lru_cache
path=Path(sys.argv[1]);out=Path(sys.argv[2]);maximum=int(sys.argv[3]) if len(sys.argv)>3 else 512
names={};levels={};exprs={};subs={};vs={};us={};parts={};big={};spines={};frames={};marks={};done={};children={};order=[]
def put(m,k,v):
    assert k not in m or m[k]==v,(k,m.get(k),v)
    m[k]=v
def csv(s):return [] if s=="-" else list(map(int,s.split(',')))
for line in path.open(encoding="utf-8"):
    q=line.split()
    if not q:continue
    t=q[0]
    if t=="N":
        i=int(q[1]);a=q[2:]
        if a==["anon"]:n=()
        elif a[0]=="str":n=names[int(a[1])]+(bytes.fromhex(a[2]).decode("utf-8"),)
        elif a[0]=="num":n=names[int(a[1])]+(int(a[2]),)
        else:raise AssertionError(a)
        put(names,i,n)
    if t=="L":put(levels,int(q[1]),q[2:])
    if t=="ZX":put(exprs,int(q[1]),q[2:])
    if t=="ZU":put(subs,int(q[1]),(csv(q[2]),csv(q[3])))
    if t=="V":put(vs,int(q[1]),q[2:])
    if t=="U":put(us,int(q[1]),csv(q[2]))
    if t=="ZW":put(parts,int(q[1]),(int(q[2]),int(q[3]),None if q[4]=="-" else int(q[4]),csv(q[5])))
    if t=="ZN":put(big,int(q[1]),int(q[2]))
    if t=="S":put(spines,int(q[1]),csv(q[2]))
    if t=="ZB":
        i,parent,e,env,sub,cl=map(int,q[1:])
        put(frames,i,(parent,e,env,sub,cl))
        children.setdefault(parent,[]).append(i)
    if t=="ZK":put(marks,int(q[1]),q[2])
    if t=="ZD":
        i=int(q[1]);v=None if q[2]=="-" else int(q[2])
        put(done,i,v);order.append(i)
assert frames and set(frames)==set(done)==set(marks)
assert len(order)==len(set(order))
params=sorted({names[int(r[1])] for r in levels.values() if r[0]=="param"},key=repr)
param_idx={x:i for i,x in enumerate(params)}
@lru_cache(None)
def level(i):
    r=levels[i];tag=r[0]
    if tag=="zero":return ("zero",)
    if tag=="succ":return ("succ",level(int(r[1])))
    if tag in ("max","imax"):return (tag,level(int(r[1])),level(int(r[2])))
    if tag=="param":return ("param",param_idx[names[int(r[1])]])
    raise ValueError(r)
def name(n):
    ps=names[n]
    if not ps or any(not isinstance(x,str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",x) for x in ps):raise ValueError(ps)
    return '.'.join(ps)
@lru_cache(None)
def subenv(i):
    ps,vals=subs[i]
    assert len(ps)==len(vals)
    ls=[("param",j) for j in range(len(params))]
    seen=set()
    for p,v in zip(ps,vals):
        if names[p] in param_idx and names[p] not in seen:
            ls[param_idx[names[p]]]=level(v)
            seen.add(names[p])
    return tuple(ls)
def inst_l(l,ls):
    if l[0]=="param":return ls[l[1]]
    return (l[0],)+tuple(inst_l(x,ls) for x in l[1:])
def inst_e(e,ls):
    tag=e[0]
    if tag=="sort":return ("sort",inst_l(e[1],ls))
    if tag=="const":return ("const",e[1],tuple(inst_l(x,ls) for x in e[2]))
    if tag=="nat":return e
    if tag=="app":return ("app",inst_e(e[1],ls),inst_e(e[2],ls))
    raise AssertionError(e)
@lru_cache(None)
def expr(i,depth=0):
    if depth>80:raise ValueError("depth")
    cl,tag,*r=exprs[i]
    if cl!="1":raise ValueError("open term")
    if tag=="sort":return ("sort",level(int(r[0])))
    if tag=="const":return ("const",name(int(r[0])),tuple(level(x) for x in csv(r[1])))
    if tag=="nat":return ("nat",int(r[0]))
    if tag=="app":return ("app",expr(int(r[0]),depth+1),expr(int(r[1]),depth+1))
    raise ValueError(tag)
@lru_cache(None)
def value(i,depth=0):
    if depth>80:raise ValueError("depth")
    tag,o,bind,a,b,c,d=vs[i]
    if o!="0" or bind!="0":raise ValueError("open value")
    a,b,c,d=map(int,(a,b,c,d))
    if tag=="Sort":return ("sort",level(a))
    if tag=="Const":return ("const",name(a),tuple(level(x) for x in us[i]))
    if tag=="Nat":
        assert a<2**32 and b<2**32
        return ("nat",a+(b<<32))
    if tag=="NatBig":
        assert big[i]>=2**64
        return ("nat",big[i])
    if tag=="App":
        h,total,prev,own=parts[i]
        assert h==a and total==c and len(own)==(total-1)%32+1 and total>0
        if prev is None:
            assert total<=32 and spines[i]==own
            r=value(h,depth+1)
        else:
            prevh,prevlen,_,_=parts[prev]
            assert total>32 and prevh==h and prevlen%32==0 and prevlen+len(own)==total
            assert spines[i]==spines[prev]+own
            r=value(prev,depth+1)
        for x in own:r=("app",r,value(x,depth+1))
        return r
    raise ValueError(tag)
def walk(e):
    args=[]
    while exprs[e][1]=="app":
        _,_,f,a=exprs[e];args.append(int(a));e=int(f)
    return [e]+args[::-1]
codes={}
def intern(d):
    if d not in codes:codes[d]=len(codes)
    return codes[d]
@lru_cache(None)
def ecode(i,s,depth=0):
    if depth>80:raise ValueError("depth")
    cl,tag,*r=exprs[i]
    if cl!="1":raise ValueError("open term")
    ls=subenv(s)
    if tag=="sort":return intern(("sort",inst_l(level(int(r[0])),ls)))
    if tag=="const":return intern(("const",name(int(r[0])),tuple(inst_l(level(x),ls) for x in csv(r[1]))))
    if tag=="nat":return intern(("nat",int(r[0])))
    if tag=="app":return intern(("app",ecode(int(r[0]),s,depth+1),ecode(int(r[1]),s,depth+1)))
    raise ValueError(tag)
@lru_cache(None)
def vcode(i,depth=0):
    if depth>80:raise ValueError("depth")
    tag,o,bind,a,b,c,d=vs[i]
    if o!="0" or bind!="0":raise ValueError("open value")
    a,b,c,d=map(int,(a,b,c,d))
    if tag=="Sort":return intern(("sort",level(a)))
    if tag=="Const":return intern(("const",name(a),tuple(level(x) for x in us[i])))
    if tag=="Nat":
        assert a<2**32 and b<2**32
        return intern(("nat",a+(b<<32)))
    if tag=="NatBig":
        assert big[i]>=2**64
        return intern(("nat",big[i]))
    if tag=="App":
        h,total,prev,own=parts[i]
        assert h==a and total==c and len(own)==(total-1)%32+1 and total>0
        if prev is None:
            assert total<=32 and spines[i]==own
            r=vcode(h,depth+1)
        else:
            prevh,prevlen,_,_=parts[prev]
            assert total>32 and prevh==h and prevlen%32==0 and prevlen+len(own)==total
            assert spines[i]==spines[prev]+own
            r=vcode(prev,depth+1)
        for x in own:r=intern(("app",r,vcode(x,depth+1)))
        return r
    raise ValueError(tag)
accepted={};memo={};selected=[];counts={};skips={}
def count(k):counts[k]=counts.get(k,0)+1
def skip(k):skips[k]=skips.get(k,0)+1
for id in order:
    parent,e,env,s,cl=frames[id]; v=done[id]; mark=marks[id]
    if env or not cl or v is None:continue
    count("successful_closed")
    try:
        if ecode(e,s)!=vcode(v):skip("nonliteral_universe_normalization_or_mismatch");continue
    except (KeyError,ValueError,RecursionError):skip("unsupported");continue
    count("exact_structural_pair")
    k=e,s,v
    if mark in ("closed-hit","memo-hit"):
        if k not in memo:skip("no_prior_exact_miss");continue
        if children.get(id):skip("hit_child");continue
        rec=("hit",id,e,s,v,[memo[k]])
    elif mark=="miss":
        cs=children.get(id,[])
        if exprs[e][1]=="app":
            roots=walk(e)
            if len(cs)!=len(roots) or any(frames[j][1]!=raw or frames[j][2]!=env or frames[j][3]!=s or j not in accepted for j,raw in zip(cs,roots)):skip("operand_dependency_unavailable");continue
            rec=("miss",id,e,s,v,[accepted[j] for j in cs])
        else:
            if cs:skip("primitive_nested_dependency");continue
            rec=("miss",id,e,s,v,[])
    else:skip("unsupported_branch");continue
    i=len(selected);selected.append(rec);accepted[id]=i
    if mark=="miss":memo[k]=i
    count("admitted_composition")
    count(mark)
# Keep a prefix. Every child/cache reference is to an earlier completed admitted event.
chosen=selected[:maximum]
assert chosen
erows=[];eids={}
vrows=[];vids={}
srows=[];sids={}
def add_e(e):
    if e in eids:return eids[e]
    cl,tag,*r=exprs[e]
    if tag=="app":
        f,a=map(int,r);fi=add_e(f);ai=add_e(a);row=f".app {fi} {ai}"
    elif tag=="sort":row=f".sort {render_l(level(int(r[0])))}"
    elif tag=="const":row=f".constant {chr(96)}{name(int(r[0]))} {render_ls(tuple(level(x) for x in csv(r[1])))}"
    elif tag=="nat":row=f".nat {int(r[0])}"
    else:raise ValueError(tag)
    i=len(erows);eids[e]=i;erows.append((e,row));return i
def render_l(l):
    if l[0]=="zero":return ".zero"
    if l[0]=="param":return f"(.param {l[1]})"
    return f"(.{l[0]} "+" ".join(render_l(x) for x in l[1:])+")"
def render_ls(ls):return "["+",".join(render_l(l) for l in ls)+"]"
def add_v(i):
    if i in vids:return vids[i]
    tag,o,bind,a,b,c,d=vs[i];a,b,c,d=map(int,(a,b,c,d))
    if tag=="Sort":node=f".sort {render_l(level(a))}"
    elif tag=="Const":node=f".constant {chr(96)}{name(a)} {render_ls(tuple(level(x) for x in us[i]))}"
    elif tag=="Nat":node=f".small {a} {b}"
    elif tag=="NatBig":node=f".large {big[i]}"
    elif tag=="App":
        h,total,prev,own=parts[i];hi=add_v(h);pi="none" if prev is None else f"(some {add_v(prev)})"
        xs=[add_v(x) for x in own]
        node=f".app {hi} {total} {pi} {xs}"
    else:raise ValueError(tag)
    idx=len(vrows);vids[i]=idx;vrows.append((i,node));return idx
def add_s(s):
    if s not in sids:sids[s]=len(srows);srows.append((s,subenv(s)))
    return sids[s]
eventrows=[]
for mark,id,e,s,v,refs in chosen:
    ei,si,vi=add_e(e),add_s(s),add_v(v)
    code=f".hit ⟨{ei},0,{si}⟩ {vi} {refs[0]}" if mark=="hit" else f".miss ⟨{ei},0,{si}⟩ {vi} {refs}"
    eventrows.append((id,code))
with out.open("w",encoding="utf-8",newline="\n") as f:
    f.write("import EvalBinding\nopen Lean4Lean CompactDependent NativeEval RawReadback EvalMachine EvalBinding\nnamespace ActualEval\n")
    for i in range(0,len(erows),128):
        f.write(f"def tr{i//128} : List RawTerm.Row := [\n")
        f.write(",\n".join(f"  ⟨{j},{raw},true,{node}⟩" for j,(raw,node) in enumerate(erows[i:i+128],i)))
        f.write("\n]\n")
    f.write("def rawTermRows : List RawTerm.Row := ["+",".join(f"tr{i//128}" for i in range(0,len(erows),128))+"].flatten\n")
    f.write("def rawTerms : Array Nat := (rawTermRows.map RawTerm.Row.rawId).toArray\n")
    f.write("def rawValues : Array Nat := #["+",".join(str(r) for r,_ in vrows)+"]\n")
    f.write("def rawSubs : Array Nat := #["+",".join(str(r) for r,_ in srows)+"]\n")
    f.write("def levels : Array (List VLevel) := #["+",".join(render_ls(ls) for _,ls in srows)+"]\n")
    for i in range(0,len(vrows),128):
        f.write(f"def vr{i//128} : List Row := [\n")
        f.write(",\n".join(f"  ⟨{j},true,{node}⟩" for j,(_,node) in enumerate(vrows[i:i+128],i)))
        f.write("\n]\n")
    f.write("def rows : List Row := ["+",".join(f"vr{i//128}" for i in range(0,len(vrows),128))+"].flatten\n")
    for i in range(0,len(eventrows),128):
        f.write(f"def ev{i//128} : List Event := [\n")
        f.write(",\n".join("  "+code for _,code in eventrows[i:i+128]))
        f.write("\n]\n")
    f.write("def events : List Event := ["+",".join(f"ev{i//128}" for i in range(0,len(eventrows),128))+"].flatten\n")
    for i in range(0,len(chosen),128):
        f.write(f"def re{i//128} : List RawEvent := [\n")
        f.write(",\n".join(f"  ⟨{id},{e},0,{s},{v},{'true' if mark=='hit' else 'false'},{[selected[j][1] for j in refs]}⟩" for mark,id,e,s,v,refs in chosen[i:i+128]))
        f.write("\n]\n")
    f.write("def rawEvents : Array RawEvent := ["+",".join(f"re{i//128}" for i in range(0,len(chosen),128))+"].flatten.toArray\n")
    f.write("""def ids : Ids := ⟨rawTerms,rawValues,rawSubs,rawEvents.map RawEvent.id⟩
def uniqueIds : Bool := decide (rawTerms.toList.Nodup ∧ rawValues.toList.Nodup ∧ rawSubs.toList.Nodup ∧ ids.events.toList.Nodup)
def runActual : Option (Nat × Nat × Nat × Nat) := do
  let ts ← RawTermInvariant.run RawTermInvariant.empty rawTermRows
  let vs ← RawReadback.decode rows #[]
  if !uniqueIds || !EvalBinding.checkAll ids ts events.toArray rawEvents then none else
    let obs : Obs := ⟨fun i=>ts.terms[i]?,fun i=>levels[i]?,fun i=>(vs[i]?).map View.expr⟩
    let ps ← EvalMachine.run obs events #[]
    return (ts.terms.size,vs.size,levels.size,ps.size)
#eval runActual
end ActualEval
""")
meta={"traceSha256":hashlib.sha256(path.read_bytes()).hexdigest(),"frames":len(frames),"counts":counts,"skips":skips,"chosenPrefix":len(chosen),"terms":len(erows),"values":len(vrows),"substitutions":len(srows),"paramNames":params,"actualRawEventIds":[r for r,_ in eventrows],"actualRawTermIds":[r for r,_ in erows],"actualRawValueIds":[r for r,_ in vrows],"actualRawSubIds":[r for r,_ in srows],"allRawValueSpinesCrossChecked":True}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
print(json.dumps({k:v for k,v in meta.items() if not k.startswith("actualRaw")},indent=2))