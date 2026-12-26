import json,sys,hashlib
from pathlib import Path
from functools import lru_cache
path,out=map(Path,sys.argv[1:3])
names={};levels={};terms={};subs={};vs={};us={};parts={};spines={};envs={};envobs={};ctxs={};cl={};pi={}
bf={};df={};fc={};marks={};arg={};bd={};eb={};children={};order=[];header=None;value=None;evs={};evd={};du=[];uu=[]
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
for e in envs:env(e)
for e in terms:need(e)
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
    assert t in ("FVar","Sort","Const","App","Lam","Pi","PiTyped")
    vids.add((c,v));vo.append((c,v))
assert children[29]==[30,31,32,33] and children[33]==[34] and children[34]==[35]
assert bf[29][2:4]==(29,31) and marks[29][-1]==("app",29,30)
assert bf[35][2:4]==(34,9) and marks[35][-1]==("lazy",34,34)
assert all(df[i]==(bf[i][1],1) for i in range(29,36))
for i in range(29,36):
    _,mode,l,r,_=bf[i]
    collect_v(fc[i],l);collect_v(fc[i],r)
for i,b,m,a,n,c in du:
    assert fc[i]==c and df[i]==("C",1)
    for v in [b,m,a]:collect_v(c,v)
for i,l,r,lt,wt,rt,n,ok,c in uu:
    assert fc[i]==c and df[i]==("C",1) and ok==1
    assert bf[i][2:4]==(l,r)
    for v in [l,r,lt,wt,rt]:collect_v(c,v)
for c,ls in ctxs.items():
    for i,v in enumerate(ls):
        prefix=ctxids[tuple(ls[:i])]
        collect_v(prefix,localtys[v])
for n in envs:collect_e(n)
for n in terms:collect_t(n)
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
s="import TypedPiReadback\nimport RawSyntax\nimport EnvArena\nimport AuxReplay\nimport DeltaAuthority\nopen Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate\nnamespace ActualDelta\n"
s+=arr("tr","RawSyntax.Row",[trow(e) for e in to])
s+=arr("er","EnvArena.Row",[erow(e) for e in eo])
s+=arr("vr","TypedPiReadback.Row",[vrow(c,v) for c,v in vo])
s+=arr("ss","(Nat×List VLevel)",[f"({j},{rls(subv(j))})" for j in sorted(subs)])
s+=arr("cx","(Nat×List Nat)",[f"({j},{ctxs[j]})" for j in sorted(ctxs)])
s+=arr("lt","(Nat×Nat)",[f"({v},{t})" for v,t in sorted(localtys.items())])
s+=arr("cn","(Nat×ClosureMachine.ClosureNode)",[f"({v},{clrow(v)})" for v in sorted(used_cl)])
tags={"Sort":"sort","Const":"const","FVar":"fvar","App":"app","Lam":"lam","Pi":"pi","PiTyped":"other"}
s+=arr("tg","(Nat×Tag)",[f"({v},.{tags[vs[v][0]]})" for v in sorted(vs)])
s+=arr("sp","(Nat×(Nat×List Nat))",[f"({v},({parts[v][0]},{spines[v]}))" for v in sorted(parts)])
s+="""
def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def makeContext (vals:List ScopedValue.View) (ids:List Nat) : Option Context := do
  let rec walk : List Nat→List Nat→List VExpr→Option Context
    | pre,[],g=>some ⟨pre.reverse,g⟩
    | pre,v::vs,g=>do
      let ctxId←(cx.find? (fun p=>p.2==pre)).map Prod.fst
      let t←lookup lt v
      let A←ScopedValue.readVal vals ctxId t
      walk (pre++[v]) vs (erase A::g)
  walk [] ids []
structure ProbeObs where
  o : NativeTyping.Obs
  cl : ClosureMachine.Obs
  ordered : o.env.Ordered
  envExact : o.env=DeltaAuthority.env
  universeExact : o.U=0

def actualObs : Option ProbeObs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := er.map EnvArena.Row.rawId
  let envRead:=fun raw=>do let i←envIds.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,envRead,lookup cx⟩
  let vals←TypedPiReadback.decode tab vr []
  let o:NativeTyping.Obs :=
    ⟨DeltaAuthority.env,0,fun i=>do makeContext vals (←lookup cx i),
      fun c v=>(ScopedValue.readVal vals c v).map erase,lookup tg,fun _=>none,fun _ v=>lookup sp v⟩
  let cl:ClosureMachine.Obs := ⟨tab.terms,tab.subs,tab.envs,ScopedValue.readVal vals,lookup cn⟩
  return ⟨o,cl,DeltaAuthority.ordered,rfl,rfl⟩

def probeUnfoldId : TypedLazy.RawUnfold := ⟨31,33,30,`id,1,2⟩
def probeUnfoldUnit : TypedLazy.RawUnfold := ⟨9,34,34,`Unit,1,0⟩
def probeUnit : TypedUnit.RawUnit := ⟨27,28,9,34,9,`PUnit,1,1⟩
-- Actual source frame 29 id unfold, actual 35 Unit unfold, actual 34 singleton.
def checkCases : Option (Bool×Bool×Bool) := do
  let b ← actualObs
  let a := TypedLazy.checkUnfold b.o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort .zero) probeUnfoldId
  let c := TypedLazy.checkUnfold b.o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort (.succ .zero)) probeUnfoldUnit
  let u := TypedUnit.checkUnit b.o (b.envExact.symm ▸ DeltaAuthority.unitAuth) (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 probeUnit
  return (a.isSome,c.isSome,u.isSome)
#eval checkCases

def EQty : VExpr := (erase ProbeAuthority.eqTy).instL [.succ .zero]
def Uty : VExpr := .const `Unit []

/-- Complete actual C29 subtree, not just successful branch-entry telemetry.
Native 30/31/32 identity, 33 wraps 34, 35 is lazy terminal on reversed
pair. Additional reduction and congruence intermediates are separately proved. -/
def checkTree (b:ProbeObs) : Option (List (Checked b.o)) := do
  let o:=b.o
  let d ← TypedLazy.checkUnfold o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort .zero) probeUnfoldId
  let u ← TypedLazy.checkUnfold o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort (.succ .zero)) probeUnfoldUnit
  let c35 ← TypedLazy.reverseCore o #[u] 5 34 9 0 (.sort (.succ .zero))
  let c34 ← TypedUnit.checkUnit o (b.envExact.symm ▸ DeltaAuthority.unitAuth) (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 probeUnit
  let e33 ← TypedLazy.fromCore o #[c34] 5 27 28 0 Uty
  let e30 ← TypedLazy.eExact o 5 14 EQty
  let e31 ← TypedLazy.eExact o 5 9 (.sort (.succ .zero))
  let e32 ← TypedLazy.eExact o 5 27 Uty
  let a ← ConversionFrames.cApp o #[e30,e31,e32,e33] 5 29 30 14 14 0 EQty (.sort .zero)
    [⟨9,9,1,none⟩,⟨27,27,2,none⟩,⟨27,28,3,none⟩] none
  let c29 ← TypedLazy.completeRight o #[a,d] 5 29 31 30 0 1 (.sort .zero)
  return [e30,e31,e32,c35,c34,e33,c29]

def exactTree : Option (List Raw) := do
  let b ← actualObs
  return (←checkTree b).map Checked.raw
def targetTree : List Raw :=
  [.E 5 14 14 EQty,.E 5 9 9 (.sort (.succ .zero)),.E 5 27 27 Uty,
   .C 5 34 9 (.sort (.succ .zero)),.C 5 27 28 Uty,.E 5 27 28 Uty,
   .C 5 29 31 (.sort .zero)]
theorem treePassed : exactTree = some targetTree := by decide +kernel
theorem casesPassed : checkCases = some (true,true,true) := by decide +kernel
#eval exactTree.map List.length
#print axioms treePassed
#print axioms casesPassed

/-- Tampered raw endpoint, mismatched head, wrong unit type/head, and
incomplete reduction step count must reject. -/
def negative : Option (List Bool) := do
  let b ← actualObs
  let d:=b.envExact.symm ▸ DeltaAuthority.deltaAuth
  let u:=b.envExact.symm ▸ DeltaAuthority.unitAuth
  return [
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with after:=29}).isNone,
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with name:=`Unit}).isNone,
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with steps2:=1}).isNone,
    (TypedUnit.checkUnit b.o u d 5 {probeUnit with whType:=9}).isNone,
    (TypedUnit.checkUnit b.o u d 5 {probeUnit with name:=`Unit}).isNone]
theorem rejectedTampering : negative=some [true,true,true,true,true] := by decide +kernel
#print axioms rejectedTampering


def expectedContext : Context := ⟨[28,27],[Uty,Uty]⟩
def eqApp (l r:VExpr) : VExpr := .app (.app (.app (.const `Eq [.succ .zero]) Uty) l) r
def rootLeft := eqApp (.bvar 1) (.bvar 1)
def rootRight : VExpr := .app (.app (.const `id [.succ .zero]) (.sort .zero)) (eqApp (.bvar 1) (.bvar 0))

def rootWitness : Option (PLift (DeltaAuthority.env.IsDefEq 0 expectedContext.gamma rootLeft rootRight (.sort .zero))) := do
  let b ← actualObs
  let q ← (←checkTree b).getLast?
  if h:q.sem=.eq expectedContext rootLeft rootRight (.sort .zero) then
    have hp:Valid b.o.env b.o.U (.eq expectedContext rootLeft rootRight (.sort .zero)) := h ▸ q.proof
    return ⟨b.envExact ▸ b.universeExact ▸ hp⟩
  else none
theorem rootExists : rootWitness.isSome=true := by decide +kernel
theorem actual_root_sound : DeltaAuthority.env.IsDefEq 0 expectedContext.gamma rootLeft rootRight (.sort .zero) := by
  obtain ⟨w,_⟩:=Option.isSome_iff_exists.mp rootExists
  exact w.down
#print axioms rootExists
#print axioms actual_root_sound

end ActualDelta
"""
out.write_text(s,encoding="utf-8")
meta={"traceSha256":hashlib.sha256(path.read_bytes()).hexdigest(),"frames":len(bf),"contexts":len(ctxs),"terms":len(to),"envs":len(eo),"values":len(vo),"DU":du,"UU":uu,"header":header,"value":value}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
print(json.dumps(meta,indent=2))
