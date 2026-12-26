import json,sys,hashlib
from pathlib import Path
from functools import lru_cache
path,out,export=map(Path,sys.argv[1:4]); family=sys.argv[4]; namespace="Actual"+family
names={};levels={};terms={};subs={};vs={};us={};parts={};spines={};envs={};envobs={};ctxs={};cl={};pi={}
bf={};df={};fc={};marks={};arg={};bd={};eb={};children={};order=[];header=None;value=None;evs={};evd={};du=[];uu=[];ir=[];memoin={};memohit={}
def put(m,k,v):
    assert k not in m or m[k]==v,(k,m.get(k),v)
    m[k]=v
def csv(x):return [] if x=="-" else list(map(int,x.split(",")))
def slots(x):return [] if x=="-" else [None if s=="u" else int(s) for s in x.split(",")]
for line in path.open(encoding="utf-8"):
    q=line.split()
    if not q:continue
    t=q[0]
    if t=="N":
        i=int(q[1]);r=q[2:];n=() if r==["anon"] else names[int(r[1])]+(bytes.fromhex(r[2]).decode() if r[0]=="str" else int(r[2]),)
        put(names,i,n)
    if t=="L":put(levels,int(q[1]),q[2:])
    if t=="V":put(vs,int(q[1]),q[2:])
    if t=="U":put(us,int(q[1]),csv(q[2]))
    if t=="S":put(spines,int(q[1]),csv(q[2]))
    if t=="YW":put(parts,int(q[1]),(int(q[2]),int(q[3]),None if q[4]=="-" else int(q[4]),csv(q[5])))
    if t=="YX":put(terms,int(q[1]),q[2:])
    if t=="YE":put(envs,int(q[1]),q[2:])
    if t=="YO":put(envobs,int(q[1]),(int(q[2]),slots(q[3])))
    if t=="ZU":put(subs,int(q[1]),(csv(q[2]),csv(q[3])))
    if t=="YC":put(ctxs,int(q[1]),csv(q[2]))
    if t=="YL":put(cl,int(q[1]),(q[2],int(q[3]),int(q[4]),int(q[5]),None if q[6]=="-" else int(q[6])))
    if t=="YT":put(pi,int(q[1]),(int(q[2]),None if q[3]=="-" else int(q[3]),int(q[4]),int(q[5])))
    if t=="B":
        i,parent=int(q[1]),int(q[2]);mode=q[3];l,r=int(q[4]),int(q[5]);context=[] if q[6]=="-" else [tuple(map(int,x.split(":"))) for x in q[6].split(",")]
        put(bf,i,(parent,mode,l,r,context));children.setdefault(parent,[]).append(i)
    if t=="FC":put(fc,int(q[1]),int(q[2]))
    if t=="D":
        i=int(q[1]);put(df,i,(q[2],None if q[3]=="-" else int(q[3])));order.append(i)
    if t=="K":marks.setdefault(int(q[1]),[]).append((q[2],int(q[3]),int(q[4])))
    if t=="P":put(arg,int(q[1]),tuple(map(int,q[2:])))
    if t=="BD":bd.setdefault(int(q[1]),[]).append((q[2],*map(int,q[3:])))
    if t=="EB":eb.setdefault(int(q[1]),[]).append(tuple(map(int,q[2:])))
    if t=="M":put(memoin,int(q[1]),tuple(map(int,q[2:])))
    if t=="H":put(memohit,int(q[1]),tuple(map(int,q[2:])))
    if t=="IR":ir.append(q[1:])
    if t=="DU":du.append(tuple(map(int,q[1:])))
    if t=="UU":uu.append(tuple(map(int,q[1:])))
    if t=="HF":header=tuple(map(int,q[1:]))
    if t=="VF":value=tuple(map(int,q[1:]))
    if t=="YB":put(evs,int(q[1]),tuple(map(int,q[2:])))
    if t=="YD":put(evd,int(q[1]),(None if q[2]=="-" else int(q[2]),int(q[3])))
assert len(bf)==len(df)==len(fc)and set(bf)==set(df)==set(fc)
assert all(bf[i][1]==df[i][0] for i in bf)
assert all(ctxs[fc[i]]==[v for v,t,x in bf[i][4]] for i in bf)
localtys={}
for _,_,_,_,ls in bf.values():
    for v,t,x in ls:
        assert x==4294967295
        put(localtys,v,t)
assert all(len(c)==len(set(c)) for c in ctxs.values())
ctxids={tuple(v):k for k,v in ctxs.items()}
assert len(ctxids)==len(ctxs)
params=sorted({names[int(r[1])] for r in levels.values() if r[0]=="param"},key=repr)
param_idx={x:i for i,x in enumerate(params)}
@lru_cache(None)
def lvl(i):
    r=levels[i];t=r[0]
    if t=="zero":return ("zero",)
    if t=="param":return ("param",param_idx[names[int(r[1])]])
    return (t,)+tuple(lvl(int(x)) for x in r[1:])
def name(i):assert all(isinstance(x,str) for x in names[i]);return '.'.join(names[i])
def rl(l):
    if l[0]=="zero":return ".zero"
    if l[0]=="param":return f"(.param {l[1]})"
    return f"(.{l[0]} "+" ".join(rl(x) for x in l[1:])+")"
def rls(ls):return "["+",".join(rl(l) for l in ls)+"]"
def subv(i):
    # Probe is a monomorphic declaration. Native identity Sub is used only
    # for source closed-target expressions/monomorphic binder terms; exact
    # closed SourceRead later checks the instantiation is identity.
    if i==0:return []
    ps,vs=subs[i];assert len(ps)==len(vs)
    v=[("param",j) for j in range(len(params))];seen=set()
    for p,l in zip(ps,vs):
        n=names[p]
        if n in param_idx and n not in seen:v[param_idx[n]]=lvl(l);seen.add(n)
    return v
@lru_cache(None)
def need(e):
    cld,k,t,*r=terms[e]
    if t=="bvar":n={int(r[0])}
    elif t=="app":n=need(int(r[0]))|need(int(r[1]))
    elif t in ("lam","pi"):n=need(int(r[0]))|{j-1 for j in need(int(r[1])) if j>0}
    else:n=set()
    assert (cld=="1")== (not n) and int(k)==(max(n)+1 if n else 0)
    return n
@lru_cache(None)
def env(e):
    t,*r=envs[e]
    if t=="empty":xs=[]
    elif t=="run":
        length,base,pre=r;xs=slots(pre)+env(int(base));assert len(xs)==int(length)
    else:raise ValueError(t)
    assert envobs[e]==(len(xs),xs)
    return xs


# raw DAG dependencies exactly as source observations, not pre-expanded syntax
tids=set();to=[];eids={};eo=[];vids=set();vo=[];used_cl=set()
def collect_t(e):
    if e in tids:return
    _,_,t,*r=terms[e]
    if t in ("app","lam","pi"):
        collect_t(int(r[0]));collect_t(int(r[1]))
    tids.add(e);to.append(e)
def collect_e(e):
    if e in eids:return
    t,*r=envs[e]
    if t=="run":collect_e(int(r[1]))
    eids[e]=len(eo);eo.append(e)
def collect_v(c,v):
    if (c,v) in vids:return
    t,o,b,a,d,nn,x=vs[v]
    if t=="FVar":assert v in ctxs[c]
    if t=="App":
        h,total,prev,own=parts[v];assert int(a)==h and int(nn)==total and len(own)==(total-1)%32+1
        if prev is None:assert total<=32 and spines[v]==own
        else:assert spines[v]==spines[prev]+own
        collect_v(c,h)
        if prev is not None:collect_v(c,prev)
        for x in own:collect_v(c,x)
    if t in ("Lam","Pi"):
        k,e,en,s,dom=cl[v];assert k==t;collect_t(e);collect_e(en);used_cl.add(v)
        for i in need(e):
            assert env(en)[i] is not None
            collect_v(c,env(en)[i])
        if dom is not None:collect_v(c,dom)
    if t=="PiTyped":
        e,x,b,d=pi[v];assert x is not None and x not in ctxs[c]
        inner=ctxids[tuple(ctxs[c]+[x])]
        collect_v(c,d);collect_v(inner,b);collect_t(e)
    assert t in ("FVar","Sort","Const","App","Lam","Pi","PiTyped","Nat")
    vids.add((c,v));vo.append((c,v))
# Match actual recursor source metadata against independently authenticated frozen export.
wire=[json.loads(x) for x in export.open(encoding="utf-8")]
rname=("Peanis",family,"rec")
def rec_record():
    for row in wire:
        for rr in row.get("inductive",{}).get("recs",[]):
            if names.get(rr["name"])==rname:return rr
    raise ValueError("missing authenticated recursor record")
rec=rec_record();minors=5 if family=="Term" else 6;first=minors+1
assert len(rec["rules"])==minors and rec["numParams"]==0 and rec["numMotives"]==1 and rec["numMinors"]==minors and rec["numIndices"]==0 and not rec["k"] and not rec["isUnsafe"]
events=[]
for q in ir:
    f,c,b,rm,m,r,n,i,rr,rhs,outv,np,nm,nmn,ni,nf,k,eta,st=map(int,q[:19])
    lit=q[19];ls,aa,assembled=map(csv,q[20:]); rule=rec["rules"][i]
    assert fc[f]==c and df[f]==("C",1) and b==bf[f][2]
    assert r==rec["name"] and rr==rule["rhs"] and n==rule["ctor"] and nf==rule["nfields"]
    assert (np,nm,nmn,ni,k,eta,st)==(0,1,minors,0,0,0,0)
    assert lit=="none" and aa==spines[b] and aa[first]==rm and rm==m
    fields=spines[m] if nf else []
    assert len(fields)==nf and assembled==aa[:first]+fields+aa[first+1:]
    for v in [b,rm,m,rhs,outv]+aa+assembled:collect_v(c,v)
    collect_t(rr)
    events.append((f,c,b,rm,m,r,n,i,rr,rhs,outv,np,nm,nmn,ni,nf,k,eta,st,lit,ls,aa,assembled))
assert len(events)==(3 if family=="Term" else 4)
# Exact bounded success subtree with actual postorder, source direct edges
# and earlier successful same-pair memo publication.
root=139 if family=="Term" else 165
ids=set()
def walk(i):
    assert i not in ids
    ids.add(i)
    for j in children.get(i,[]):walk(j)
walk(root)
assert ids==set(range(root,150 if family=="Term" else 177))
post=[i for i in order if i in ids];idx={i:k for k,i in enumerate(post)}
evmap={x[0]:j for j,x in enumerate(events)}
recipes={}
for i in post:
    parent,mode,l,r,_=bf[i];c=fc[i];cs=children.get(i,[])
    assert df[i]==(mode,1)
    collect_v(c,l);collect_v(c,r)
    if mode=="E":
        if l==r:
            assert not cs and marks[i][-1]==("id",l,r)
            recipes[i]=".ident"
        elif cs:
            assert len(cs)==1 and bf[cs[0]][1:4]==("C",l,r)
            recipes[i]=f".core {idx[cs[0]]}"
        else:
            assert memohit[i]==(l,r)
            prev=[p for p in post if idx[p]<idx[i] and memoin.get(p)==(l,r) and fc[p]==c]
            assert len(prev)==1 and bf[prev[0]][1:4]==("E",l,r)
            recipes[i]=f".memo {idx[prev[0]]}"
    else:
        assert mode=="C" and i in evmap
        kind,a,b=marks[i][-1];j=evmap[i]
        if kind=="quick-reduced":
            assert not cs and a==b==r
            recipes[i]=f".finish {j} 12"
        else:
            assert kind=="app" and b==r and len(cs)>=2
            collect_v(c,a);collect_v(c,b)
            la,ra=spines[a],spines[b]
            assert len(la)==len(ra)==len(cs)-1
            assert bf[cs[0]][1:4]==("E",parts[a][0],parts[b][0])
            for k,x,y in zip(cs[1:],la,ra):assert bf[k][1:4]==("E",x,y)
            recipes[i]=f".app {j} 12 {a} {idx[cs[0]]} {[idx[k] for k in cs[1:]]}"
keep={0}
for e in events:
    c=e[1];ls=ctxs[c]
    for i,v in enumerate(ls):
        prefix=ctxids[tuple(ls[:i])];keep.add(prefix)
        collect_v(prefix,localtys[v])
    keep.add(c)
def rs(xs):return "["+",".join("none" if x is None else f"some {x}" for x in xs)+"]"
def trow(e):
    cld,k,t,*r=terms[e]
    if t=="sort":n=f".sort {rl(lvl(int(r[0])))}"
    elif t=="const":n=f".const {chr(96)}{name(int(r[0]))} {rls([lvl(i) for i in csv(r[1])])}"
    else:n=f".{t} "+" ".join(r)
    return f"⟨{e},{'true' if cld=='1' else 'false'},{k},{n}⟩"
def erow(e):
    t,*r=envs[e]
    n=".empty" if t=="empty" else f".run {rs(slots(r[2]))} {eids[int(r[1])]} {r[0]}"
    return f"⟨{eids[e]},{e},{n},{rs(env(e))}⟩"
def clrow(v):
    kind,e,en,s,d=cl[v]
    return f"⟨.{kind.lower()},{e},{en},{s},"+("none" if d is None else f"some {d}")+"⟩"
def vrow(c,v):
    t,o,b,a,d,nn,x=vs[v]
    if t=="PiTyped":
        e,binder,body,dom=pi[v];inner=ctxids[tuple(ctxs[c]+[binder])]
        n=f".piTyped ⟨{e},{binder},{body},{dom},{inner}⟩"
    else:
        if t=="FVar":q=".fvar"
        elif t=="Sort":q=f".sort {rl(lvl(int(a)))}"
        elif t=="Const":q=f".const {chr(96)}{name(int(a))} {rls([lvl(j) for j in us[v]])}"
        elif t=="Nat":q=f".small {a} {d}"
        elif t=="App":
            h,total,prev,own=parts[v];q=f".app {h} {total} "+("none" if prev is None else f"(some {prev})")+f" {own}"
        elif t in ("Lam","Pi"):q=f".closure {clrow(v)}"
        else:raise ValueError(t)
        n=f".ordinary ({q})"
    return f"⟨{c},{v},{n}⟩"
def arr(name,typ,rows):return f"def {name} : List {typ} := [\n"+",\n".join("  "+s for s in rows)+"\n]\n"
def rawframe(i):
    parent,m,l,r,_=bf[i];c=fc[i];res=df[i][1]
    rhs="none" if m=="T" else f"some {r}"
    ac=f"some {arg[i][1]}" if m=="A" else "none"
    return f"⟨{i},{parent},{c},.{m},{l},{rhs},{res},{ac},.{branches[i]},{children.get(i,[])}⟩"
s="import TypedPiReadback\nimport RawSyntax\nimport EnvArena\nimport AuxReplay\nimport NativeFormTerm\nopen Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate\nnamespace "+namespace+"\n"
s+=arr("tr","RawSyntax.Row",[trow(e) for e in to])
s+=arr("er","EnvArena.Row",[erow(e) for e in eo])
s+=arr("vr","TypedPiReadback.Row",[vrow(c,v) for c,v in vo])
s+=arr("ss","(Nat×List VLevel)",[f"({j},{rls(subv(j))})" for j in sorted(subs)])
s+=arr("cx","(Nat×List Nat)",[f"({j},{ctxs[j]})" for j in sorted(ctxs)])
s+=arr("lt","(Nat×Nat)",[f"({v},{t})" for v,t in sorted(localtys.items())])
s+=arr("cn","(Nat×ClosureMachine.ClosureNode)",[f"({v},{clrow(v)})" for v in sorted(used_cl)])
s+=arr("sp","(Nat×(Nat×List Nat))",[f"({v},({parts[v][0]},{spines[v]}))" for v in sorted(parts)])
tags={"Sort":"sort","Const":"const","FVar":"fvar","App":"app","Lam":"lam","Pi":"pi","PiTyped":"other","Nat":"nat"}
s+=arr("tg","(Nat×Tag)",[f"({v},.{tags[vs[v][0]]})" for v in sorted(vs)])
def event(e):
    f,c,b,rm,m,r,n,i,rr,rhs,outv,np,nm,nmn,ni,nf,k,eta,st,lit,ls,aa,all=e
    kind={"zero":"zero","succ":"succ","none":"ctor"}[lit]
    return f"⟨{c},{b},{rm},{m},{chr(96)}{name(r)},{chr(96)}{name(n)},{i},{rr},{rhs},{outv},{np},{nm},{nmn},{ni},{nf},false,false,false,.{kind},{rls([lvl(j) for j in ls])},{aa},{all}⟩"
s+=arr("events","NativeNatIota.Event",[event(e) for e in events])
s+=arr("ruleIds","(Nat×Nat)",[f"({i},{r['rhs']})" for i,r in enumerate(rec["rules"])])
def plan(i):
    parent,mode,l,r,_=bf[i]
    return f"⟨⟨{i},{parent},{fc[i]},.{mode},{l},{r},{children.get(i,[])}⟩,{recipes[i]}⟩"
s+=arr("plans","FormTermTree.Plan",[plan(i) for i in post])
s+=f"def expectedIds : List Nat := {post}\n"
s+="""
def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def makeContext (vals:List ScopedValue.View) (ids:List Nat) : Option (List RExpr) := do
  let rec walk : List Nat→List Nat→List RExpr→Option (List RExpr)
    | pre,[],g=>some g
    | pre,v::vs,g=>do
      let ctxId←(cx.find? (fun p=>p.2==pre)).map Prod.fst
      let t←lookup lt v
      let A←ScopedValue.readVal vals ctxId t
      walk (pre++[v]) vs (A::g)
  walk [] ids []

def actualObs : Option NativeNatIota.Obs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := er.map EnvArena.Row.rawId
  let envRead:=fun raw=>do let i←envIds.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,envRead,lookup cx⟩
  let vals←TypedPiReadback.decode tab vr []
  return ⟨fun i=>do makeContext vals (←lookup cx i),ScopedValue.readVal vals,tab.terms,lookup sp,
    fun n i=>if n=RECNAME then lookup ruleIds i else none⟩

def checkCases : Option (List Bool) := do
  let o ← actualObs
  return events.map fun e=>(NativeFormTerm.check o e NatIotaAuthority.nty).isSome
#eval checkCases

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
#eval checkCases == some EXPECTEDBOOL
def typedObs (o:NativeNatIota.Obs) : NativeTyping.Obs :=
  ⟨FormTermAuthority.env,0,
    fun c=>do let g ← o.contexts c; let ids ← lookup cx c; return ⟨ids.reverse,g.map erase⟩,
    fun c v=>(o.values c v).map erase,lookup tg,fun _=>none,fun _ v=>o.spines v⟩
def tree (o:NativeNatIota.Obs) : Option (List (FormTermTree.Verified (typedObs o))) :=
  FormTermTree.replay o (typedObs o) rfl rfl events [] plans
def treeIds : Option (List Nat) := do
  let o ← actualObs
  return (←tree o).map (·.f.id)
#eval treeIds
#eval treeIds == some expectedIds

def negative : Option (List Bool) := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  return [
    (NativeFormTerm.check o {e with rhsExpr:=0} a).isNone,
    (NativeFormTerm.check o {e with ordinal:=99} a).isNone,
    (NativeFormTerm.check o {e with assembled:=e.assembled.reverse} a).isNone,
    (NativeFormTerm.check o {e with major:=0} a).isNone,
    (NativeFormTerm.check o {e with nfields:=0} a).isNone,
    (NativeFormTerm.check o {e with eta:=true} a).isNone,
    (NativeFormTerm.check o {e with levels:=[]} a).isNone]
#eval negative




def oneCase (i:Nat) : Option Bool := do
  let o ← actualObs
  let e ← events[i]?
  return (NativeFormTerm.check o e NatIotaAuthority.nty).isSome
theorem pass0 : oneCase 0=some true := by decide +kernel
theorem pass1 : oneCase 1=some true := by decide +kernel
theorem pass2 : oneCase 2=some true := by decide +kernel
def oneNegative (i:Nat) : Option Bool := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  let altered:=match i with
    | 0=>{e with rhsExpr:=0}
    | 1=>{e with ordinal:=99}
    | 2=>{e with assembled:=e.assembled.reverse}
    | 3=>{e with major:=0}
    | 4=>{e with nfields:=0}
    | 5=>{e with eta:=true}
    | _=>{e with levels:=[]}
  return (NativeFormTerm.check o altered a).isNone
theorem neg0 : oneNegative 0=some true := by decide +kernel
theorem neg1 : oneNegative 1=some true := by decide +kernel
theorem neg2 : oneNegative 2=some true := by decide +kernel
theorem neg3 : oneNegative 3=some true := by decide +kernel
theorem neg4 : oneNegative 4=some true := by decide +kernel
theorem neg5 : oneNegative 5=some true := by decide +kernel
theorem neg6 : oneNegative 6=some true := by decide +kernel
#print axioms pass0
#print axioms pass1
#print axioms pass2
#print axioms neg0
#print axioms neg1
#print axioms neg2
#print axioms neg3
#print axioms neg4
#print axioms neg5
#print axioms neg6

EXTRAPASS
end NSNAME
"""
s=s.replace("RECNAME",chr(96)+".".join(rname)).replace("NSNAME",namespace).replace("EXTRAPASS","theorem pass3 : oneCase 3=some true := by decide +kernel\n#print axioms pass3" if family=="Form" else "").replace("EXPECTEDBOOL","["+ ",".join(["true"]*len(events))+"]")
if family=="Form":
    import re
    s=re.sub(r"(?m)^theorem (pass|neg)\d+[^\r\n]*(\r?\n)?","",s)
    s=re.sub(r"(?m)^#print axioms (pass|neg)\d+[^\r\n]*(\r?\n)?","",s)
out.write_text(s,encoding="utf-8")
meta={"traceSha256":hashlib.sha256(path.read_bytes()).hexdigest(),"exportSha256":hashlib.sha256(export.read_bytes()).hexdigest(),"frames":len(bf),"events":events,"contexts":len(keep),"terms":len(to),"envs":len(eo),"values":len(vo),"ruleIds":[r["rhs"] for r in rec["rules"]],"postorder":post,"recipes":recipes}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
print(json.dumps(meta,indent=2))
