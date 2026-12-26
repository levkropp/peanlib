import json,sys,hashlib
from pathlib import Path
from functools import lru_cache
path,out,export=map(Path,sys.argv[1:4])
names={};levels={};terms={};subs={};vs={};us={};parts={};spines={};envs={};envobs={};ctxs={};cl={};pi={}
bf={};df={};fc={};marks={};arg={};bd={};eb={};children={};order=[];header=None;value=None;evs={};evd={};du=[];uu=[];ir=[]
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
# Independent authenticated serialized Nat.rec group supplies original rule IDs,
# ctor ordinals, field counts and universe parameter list.
wire=[json.loads(x) for x in export.open(encoding="utf-8")]
def rec_record():
    for row in wire:
        for rr in row.get("inductive",{}).get("recs",[]):
            if names.get(rr["name"])==("Nat","rec"):return rr
    raise ValueError("missing Nat.rec source record")
rec=rec_record()
assert len(rec["rules"])==2 and rec["numParams"]==0 and rec["numMotives"]==1 and rec["numMinors"]==2 and rec["numIndices"]==0 and not rec["k"] and not rec["isUnsafe"]
events=[]
for q in ir:
    f,c,b,rm,m,r,n,i,rr,rhs,outv,np,nm,nmn,ni,nf,k,eta,st=map(int,q[:19])
    lit=q[19];ls,aa,assembled=map(csv,q[20:]); rule=rec["rules"][i]
    assert fc[f]==c and df[f]==("C",1) and b==bf[f][2]
    assert r==rec["name"] and rr==rule["rhs"] and n==rule["ctor"] and nf==rule["nfields"]
    assert (np,nm,nmn,ni,k,eta,st)==(0,1,2,0,0,0,0)
    assert aa==spines[b] and aa[3]==rm
    assert assembled==aa[:3]+(assembled[3:4] if i==1 else [])+aa[4:]
    for v in [b,rm,m,rhs,outv ]+aa+assembled:collect_v(c,v)
    collect_t(rr)
    events.append((f,c,b,rm,m,r,n,i,rr,rhs,outv,np,nm,nmn,ni,nf,k,eta,st,lit,ls,aa,assembled))
assert len(events)==2 and {e[7] for e in events}=={0,1}
assert children[77]==[78,79,81] and children[79]==[80] and children[81]==[82]
assert bf[77][2:4]==(44,46) and marks[77][-1]==("app",53,46)
assert bf[82][2:4]==(52,42) and marks[82][-1]==("quick-reduced",42,42)
assert all(df[i]==(bf[i][1],1) for i in range(77,83))
for i in range(77,83):
    _,mode,l,r,_=bf[i]
    collect_v(fc[i],l);collect_v(fc[i],r)
collect_v(7,53)
keep={0}
for e in events:
    c=e[1];ls=ctxs[c]
    for i,v in enumerate(ls):
        prefix=ctxids[tuple(ls[:i])];keep.add(prefix)
        collect_v(prefix,localtys[v])
    keep.add(c)
for c in keep: assert ctxs[c]==ctxs[c]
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
s="import TypedPiReadback\nimport RawSyntax\nimport EnvArena\nimport AuxReplay\nimport NativeNatIota\nopen Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate\nnamespace ActualIota\n"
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
    fun n i=>if n=`Nat.rec then lookup ruleIds i else none⟩

def checkCases : Option (List Bool) := do
  let o ← actualObs
  return events.map fun e=>(NativeNatIota.check o e NatIotaAuthority.nty).isSome
#eval checkCases

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem bothPassed : checkCases=some [true,true] := by decide +kernel
def negative : Option (List Bool) := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  return [
    (NativeNatIota.check o {e with rhsExpr:=24} a).isNone,
    (NativeNatIota.check o {e with ordinal:=0} a).isNone,
    (NativeNatIota.check o {e with assembled:=[15,42,43,48]} a).isNone,
    (NativeNatIota.check o {e with major:=49} a).isNone,
    (NativeNatIota.check o {e with out:=55} a).isNone,
    (NativeNatIota.check o {e with eta:=true} a).isNone,
    (NativeNatIota.check o {e with levels:=[]} a).isNone]
theorem negativePassed : negative=some [true,true,true,true,true,true,true] := by decide +kernel
#print axioms bothPassed
#print axioms negativePassed


def typedObs (o:NativeNatIota.Obs) : NativeTyping.Obs :=
  ⟨NatIotaAuthority.env,0,
    fun c=>do let g ← o.contexts c; let ids ← lookup cx c; return ⟨ids.reverse,g.map erase⟩,
    fun c v=>(o.values c v).map erase,lookup tg,fun _=>none,fun _ v=>o.spines v⟩

def tree (o:NativeNatIota.Obs) : Option (List (NativeTyping.Checked (typedObs o))) := do
  let t:=typedObs o
  let es ← events[0]?
  let ez ← events[1]?
  let ps ← NativeNatIota.post o es NatIotaAuthority.nty 53 6
  let pz ← NativeNatIota.post o ez NatIotaAuthority.nty 42 6
  let s ← NativeNatIota.toFrame o t rfl rfl es NatIotaAuthority.nty 53 ps
  let c82 ← NativeNatIota.toFrame o t rfl rfl ez NatIotaAuthority.nty 42 pz
  let N:=erase NatIotaAuthority.nty
  let F:=VExpr.forallE N (.forallE N N)
  let e78 ← TypedLazy.eExact t 7 43 F
  let c80 ← NativeNatIota.sameRead t 7 49 1 N
  let e79 ← TypedLazy.fromCore t #[c80] 7 49 1 0 N
  let e81 ← TypedLazy.fromCore t #[c82] 7 52 42 0 N
  let ap ← ConversionFrames.cApp t #[e78,e79,e81] 7 53 46 43 43 0 F N
    [⟨49,1,1,none⟩,⟨52,42,2,none⟩] none
  let c77 ← NativeNatIota.completeLeft t #[s,ap] 7 44 46 53 0 1 N
  return [e78,c80,e79,c82,e81,c77]

def treeRaw : Option (List NativeTyping.Raw) := do
  let o ← actualObs
  return (←tree o).map NativeTyping.Checked.raw

def targetTree : List NativeTyping.Raw :=
  let N:=erase NatIotaAuthority.nty
  let F:=VExpr.forallE N (.forallE N N)
  [.E 7 43 43 F,.C 7 49 1 N,.E 7 49 1 N,.C 7 52 42 N,.E 7 52 42 N,.C 7 44 46 N]
#eval treeRaw.map List.length
theorem treePassed : treeRaw=some targetTree := by decide +kernel

def rootCtx : NativeTyping.Context :=
  let N:=erase NatIotaAuthority.nty
  ⟨[43,42],[.forallE N (.forallE N N),N]⟩
def rootL : RExpr := SleanIota.apps (.const `Nat.rec [.succ .zero]) [
  .lam NatIotaAuthority.nty NatIotaAuthority.nty,.bvar 1,.bvar 0,
  NatIotaAuthority.sc NatIotaAuthority.z]
def rootR : RExpr := SleanIota.apps (.bvar 0) [NatIotaAuthority.z,.bvar 1]
def rootWitness : Option (PLift (NatIotaAuthority.env.IsDefEq 0 rootCtx.gamma (erase rootL) (erase rootR) (erase NatIotaAuthority.nty))) := do
  let o ← actualObs
  let t ← tree o
  let q ← t.getLast?
  if h:q.sem=.eq rootCtx (erase rootL) (erase rootR) (erase NatIotaAuthority.nty) then
    have hp : NativeTyping.Valid NatIotaAuthority.env 0 (.eq rootCtx (erase rootL) (erase rootR) (erase NatIotaAuthority.nty)) := h ▸ q.proof
    return ⟨hp⟩
  else none
theorem rootExists : rootWitness.isSome = true := by decide +kernel
theorem root_sound : NatIotaAuthority.env.IsDefEq 0 rootCtx.gamma (erase rootL) (erase rootR) (erase NatIotaAuthority.nty) := by
  obtain ⟨w,_⟩:=Option.isSome_iff_exists.mp rootExists
  exact w.down

#print axioms treePassed
#print axioms rootExists
#print axioms root_sound

end ActualIota
"""
out.write_text(s,encoding="utf-8")
meta={"traceSha256":hashlib.sha256(path.read_bytes()).hexdigest(),"exportSha256":hashlib.sha256(export.read_bytes()).hexdigest(),"frames":len(bf),"events":events,"contexts":len(keep),"terms":len(to),"envs":len(eo),"values":len(vo),"ruleIds":[r["rhs"] for r in rec["rules"]]}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
print(json.dumps(meta,indent=2))
