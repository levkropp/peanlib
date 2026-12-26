import json,sys,hashlib,re,collections
from pathlib import Path
from functools import lru_cache
path=Path(sys.argv[1]);out=Path(sys.argv[2]);limit=int(sys.argv[3]) if len(sys.argv)>3 else 32
names={};levels={};terms={};subs={};vs={};us={};parts={};big={};spines={};envrows={};envobs={};ctxs={};clnodes={}
eb={};ek={};ed={};ib={};ik={};ip={};idone={}
def put(m,k,v):
    assert k not in m or m[k]==v,(k,m.get(k),v)
    m[k]=v
def csv(s):return [] if s=="-" else list(map(int,s.split(',')))
def slots(s):return [] if s=="-" else [None if x=="u" else int(x) for x in s.split(',')]
for line in path.open(encoding="utf-8"):
    q=line.split()
    if not q:continue
    t=q[0]
    if t=="N":
        i=int(q[1]);a=q[2:]
        if a==["anon"]:n=()
        elif a[0]=="str":n=names[int(a[1])]+(bytes.fromhex(a[2]).decode(),)
        elif a[0]=="num":n=names[int(a[1])]+(int(a[2]),)
        else:raise ValueError(a)
        put(names,i,n)
    if t=="L":put(levels,int(q[1]),q[2:])
    if t=="U":put(us,int(q[1]),csv(q[2]))
    if t=="V":put(vs,int(q[1]),q[2:])
    if t=="S":put(spines,int(q[1]),csv(q[2]))
    if t=="YX":put(terms,int(q[1]),q[2:])
    if t=="ZU":put(subs,int(q[1]),(csv(q[2]),csv(q[3])))
    if t=="YC":put(ctxs,int(q[1]),csv(q[2]))
    if t=="YE":put(envrows,int(q[1]),q[2:])
    if t=="YO":put(envobs,int(q[1]),(int(q[2]),slots(q[3])))
    if t=="YL":put(clnodes,int(q[1]),(q[2],int(q[3]),int(q[4]),int(q[5]),None if q[6]=="-" else int(q[6])))
    if t=="YW":put(parts,int(q[1]),(int(q[2]),int(q[3]),None if q[4]=="-" else int(q[4]),csv(q[5])))
    if t=="YN":put(big,int(q[1]),int(q[2]))
    if t=="YB":put(eb,int(q[1]),tuple(map(int,q[2:])))
    if t=="YK":put(ek,int(q[1]),q[2])
    if t=="YD":put(ed,int(q[1]),(None if q[2]=="-" else int(q[2]),int(q[3])))
    if t=="IB":put(ib,int(q[1]),tuple(map(int,q[2:])))
    if t=="IK":put(ik,int(q[1]),q[2])
    if t=="IP":put(ip,int(q[1]),int(q[2]))
    if t=="ID":put(idone,int(q[1]),(None if q[2]=="-" else int(q[2]),int(q[3])))
assert set(envrows)==set(envobs)
assert set(eb)==set(ed) and set(ib)==set(idone)
params=sorted({names[int(r[1])] for r in levels.values() if r[0]=="param"},key=repr)
param_idx={x:i for i,x in enumerate(params)}
def name(n):
    ps=names[n]
    if not ps or any(not isinstance(x,str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",x) for x in ps):raise ValueError(ps)
    return '.'.join(ps)
@lru_cache(None)
def lvl(i):
    r=levels[i];tag=r[0]
    if tag=="zero":return ("zero",)
    if tag=="succ":return ("succ",lvl(int(r[1])))
    if tag in ("max","imax"):return (tag,lvl(int(r[1])),lvl(int(r[2])))
    if tag=="param":return ("param",param_idx[names[int(r[1])]])
    raise ValueError(r)
@lru_cache(None)
def subenv(s):
    ps,vals=subs[s];assert len(ps)==len(vals)
    v=[("param",j) for j in range(len(params))];seen=set()
    for p,l in zip(ps,vals):
        n=names[p]
        if n in param_idx and n not in seen:v[param_idx[n]]=lvl(l);seen.add(n)
    return tuple(v)
def inst_l(l,ls):
    if l[0]=="param":return ls[l[1]]
    return (l[0],)+tuple(inst_l(x,ls) for x in l[1:])
@lru_cache(None)
def env(e):
    tag,*r=envrows[e]
    if tag=="empty":v=[]
    elif tag=="run":
        length,base,pre=r;length=int(length);base=int(base);pre=slots(pre);assert 0<len(pre)<=6 and base<e
        v=pre+env(base);assert len(v)==length
    elif tag=="dense":
        length,tail,sid,past,pre=r;length=int(length);tail=int(tail);pre=slots(pre)
        assert pre and tail<e
        rest=env(tail);v=pre+rest;assert len(v)==length
        if sid=="-":assert not rest and past=="-"
        else:
            sid,past=int(sid),int(past);assert sid<e and len(pre)<=past<=length
            assert v[past:]==env(sid)
    elif tag=="sparse":
        length,words,sv=r;length=int(length);words=csv(words);sv=slots(sv)
        mask=[bool((words[i//64]>>(i%64))&1) if i//64<len(words) else False for i in range(length)]
        assert all(x is not None for x in sv) and sum(mask)==len(sv)
        it=iter(sv);v=[next(it) if b else None for b in mask][::-1]
    else:raise ValueError(tag)
    n,actual=envobs[e]; assert n==len(v) and actual==v,(e,tag,n,actual,v)
    return v
for e in envrows:env(e)
assert all(len(c)==len(set(c)) for c in ctxs.values())
codes=[];index={}
def intern(d):
    if d not in index:index[d]=len(codes);codes.append(d)
    return index[d]
@lru_cache(None)
def need(c):
    t,*r=codes[c]
    if t=="bvar":return frozenset([r[0]])
    if t=="app":return need(r[0])|need(r[1])
    if t in ("lam","pi"):return need(r[0])|frozenset(i-1 for i in need(r[1]) if i>0)
    return frozenset()
@lru_cache(None)
def term(e,depth=0):
    if depth>80:raise ValueError("term depth")
    cl,k,t,*r=terms[e];k=int(k)
    if t=="bvar":d=(t,int(r[0]))
    elif t=="sort":d=(t,lvl(int(r[0])))
    elif t=="const":d=(t,name(int(r[0])),tuple(lvl(i) for i in csv(r[1])))
    elif t=="nat":d=(t,int(r[0]))
    elif t in ("app","lam","pi"):d=(t,term(int(r[0]),depth+1),term(int(r[1]),depth+1))
    else:raise ValueError(t)
    c=intern(d); ns=need(c);assert k==(max(ns)+1 if ns else 0) and (cl=="1")== (not ns),(e,cl,k,ns)
    return c
@lru_cache(None)
def lift(c,n,k=0):
    t,*r=codes[c]
    if t=="bvar":return intern((t,r[0]+n if r[0]>=k else r[0]))
    if t=="app":return intern((t,lift(r[0],n,k),lift(r[1],n,k)))
    if t in ("lam","pi"):return intern((t,lift(r[0],n,k),lift(r[1],n,k+1)))
    return c
@lru_cache(None)
def substitute(c,ctx,env_id,sub,depth=0,guard=0):
    if guard>100:raise ValueError("sub depth")
    t,*r=codes[c]
    if t=="bvar":
        i=r[0]
        if i<depth:return c
        slots=env(env_id);j=i-depth
        if j>=len(slots) or slots[j] is None:raise ValueError("unread")
        return lift(value(ctx,slots[j],guard+1),depth)
    if t=="sort":return intern((t,inst_l(r[0],subenv(sub))))
    if t=="const":return intern((t,r[0],tuple(inst_l(l,subenv(sub)) for l in r[1])))
    if t=="nat":return c
    if t=="app":return intern((t,substitute(r[0],ctx,env_id,sub,depth,guard+1),substitute(r[1],ctx,env_id,sub,depth,guard+1)))
    if t in ("lam","pi"):return intern((t,substitute(r[0],ctx,env_id,sub,depth,guard+1),substitute(r[1],ctx,env_id,sub,depth+1,guard+1)))
    raise ValueError(t)
@lru_cache(None)
def value(ctx,v,guard=0):
    if guard>100:raise ValueError("value depth")
    t,o,bind,a,b,c,d=vs[v];a,b,c,d=map(int,(a,b,c,d))
    if t=="FVar":
        if v not in ctxs[ctx]:raise ValueError("not active")
        return intern(("bvar",ctxs[ctx][::-1].index(v)))
    if t=="Sort":return intern(("sort",lvl(a)))
    if t=="Const":return intern(("const",name(a),tuple(lvl(x) for x in us[v])))
    if t=="Nat":assert a<2**32 and b<2**32;return intern(("nat",a+(b<<32)))
    if t=="NatBig":assert big[v]>=2**64;return intern(("nat",big[v]))
    if t=="App":
        h,total,prev,own=parts[v];assert h==a and total==c and total>0 and len(own)==(total-1)%32+1
        if prev is None:
            assert total<=32 and spines[v]==own
            r=value(ctx,h,guard+1)
        else:
            ph,plen,_,_=parts[prev];assert ph==h and plen%32==0 and plen+len(own)==total and total>32
            assert spines[v]==spines[prev]+own
            r=value(ctx,prev,guard+1)
        for x in own:r=intern(("app",r,value(ctx,x,guard+1)))
        return r
    if t in ("Lam","Pi"):
        tag,e,k,s,dom=clnodes[v];assert tag==t and e==a and k==b and s==c and (t!="Pi" or dom==d)
        r=substitute(term(e),ctx,k,s,0,guard+1);desc=codes[r]
        assert desc[0] == t.lower()
        if t=="Pi" and value(ctx,dom,guard+1)!=desc[1]:raise ValueError("Pi level/domain mismatch")
        return r
    raise ValueError(t)
def rawagree(a,b,needs):
    a,b=env(a),env(b)
    return all(i<len(a) and i<len(b) and a[i] is not None and a[i]==b[i] for i in needs)
counts=collections.Counter();rawclosures=[];rawbvars=[];rawinst=[]
for id,(e,en,s,ctx) in eb.items():
    v,ce=ed[id]
    tag=terms[e][2];mark=ek.get(id)
    counts[("eval",tag,mark)]+=1
    if v is None or ce!=ctx:continue
    if tag=="bvar":
        i=int(terms[e][3])
        if i<len(env(en)) and env(en)[i]==v:
            counts["raw_bvar"]+=1
            rawbvars.append((id,e,en,s,ctx,v))
        else:counts["raw_bvar_unavailable"]+=1
    else:
        if v not in clnodes:continue
        kind,te,kept,sub,dom=clnodes[v]
        if te!=e or sub!=s or kind.lower()!=tag:counts["closure_payload_mismatch"]+=1;continue
        try:
            c=term(e);ns=need(c)
            if rawagree(en,kept,ns):
                counts["raw_closure"]+=1
                rawclosures.append((id,e,en,s,ctx,v))
            else:counts["closure_trim_mismatch"]+=1
        except (ValueError,KeyError,RecursionError):counts["closure_term_unsupported"]+=1
for id,(clo,arg,ctx) in ib.items():
    v,ce=idone[id];kind=ik.get(id);counts[("inst",kind)]+=1
    if v is None or ctx!=ce or kind!="ordinary" or id not in ip or clo not in clnodes:continue
    p=ip[id];kept=clnodes[clo][2]
    if env(p)==[arg]+env(kept):
        counts["raw_inst"]+=1
        rawinst.append((id,clo,arg,p,v,ctx))
    else:counts["inst_push_mismatch"]+=1
# Select representative actual typed scope cases, preferring nonempty captured
# environments/active scopes and ordinary misses, not just trivial closures.
def cl_ok(r):
    id,e,en,s,ctx,v=r;k=clnodes[v][2]
    return substitute(term(e),ctx,en,s)==value(ctx,v) and substitute(term(e),ctx,k,s)==value(ctx,v)
def bv_ok(r):
    id,e,en,s,ctx,v=r
    return substitute(term(e),ctx,en,s)==value(ctx,v)
def inst_ok(r):
    id,clo,arg,p,v,ctx=r
    kind,e,kept,sub,dom=clnodes[clo]
    vc=value(ctx,clo)
    t=term(e);body=codes[t][2]
    return substitute(body,ctx,p,sub)==value(ctx,v) and codes[vc][0]==kind.lower() and value(ctx,arg)>=0
def select(rs,kind,score,ok,limit):
    chosen=[];seen=set();tested=0
    for q in sorted(rs,key=score,reverse=True):
        k=q[1:]
        if k in seen:continue
        seen.add(k);tested+=1
        try:
            if not ok(q):continue
        except (KeyError,ValueError,RecursionError):continue
        chosen.append(q)
        if len(chosen)>=limit:break
    counts[f"tested_{kind}"]=tested
    return chosen
# Avoid only the hardest huge scope terms: prefer supported active scope but small environment.
cc=select(rawclosures,"closure",lambda r:(bool(ctxs[r[4]]),bool(need(term(r[1]))),ek.get(r[0])=="miss",-len(env(r[2]))),cl_ok,limit)
bc=select(rawbvars,"bvar",lambda r:(bool(ctxs[r[4]]),vs[r[5]][0]=="FVar",-len(env(r[2]))),bv_ok,limit)
ic=select(rawinst,"inst",lambda r:(bool(ctxs[r[5]]),bool(env(clnodes[r[1]][2])),-len(env(r[3]))),inst_ok,limit)
c_by={ (x[5],x[4]):x for x in rawclosures}
pairs=[]
selected_c={x[0] for x in cc}
for i in ic:
    cand=c_by.get((i[1],i[5]))
    if cand is not None:
        try:
            if not cl_ok(cand):continue
        except (KeyError,ValueError,RecursionError):continue
        if cand[0] not in selected_c:cc.append(cand);selected_c.add(cand[0])
        pairs.append((cand[0],i[0]))
assert cc and bc and ic
# Raw recursive source DAG collection, no expanded Python term authority.
termids=set();torder=[];envmap={};eorder=[];valuekeys=set();vorder=[];sused=set();cused=set();clused=set()
def collect_term(e):
    if e in termids:return
    cl,k,t,*r=terms[e]
    if t in ("app","lam","pi"):
        collect_term(int(r[0]));collect_term(int(r[1]))
    termids.add(e);torder.append(e)
def collect_env(e):
    if e in envmap:return
    t,*r=envrows[e]
    if t=="run":collect_env(int(r[1]))
    elif t=="dense":
        collect_env(int(r[1]))
        if r[2]!="-":collect_env(int(r[2]))
    envmap[e]=len(eorder);eorder.append(e)
def collect_value(ctx,v):
    key=ctx,v
    if key in valuekeys:return
    cused.add(ctx)
    t,o,bind,a,b,c,d=vs[v]
    if t=="App":
        h,total,prev,own=parts[v];collect_value(ctx,h)
        if prev is not None:collect_value(ctx,prev)
        for x in own:collect_value(ctx,x)
    elif t in ("Lam","Pi"):
        kind,e,k,s,dom=clnodes[v];clused.add(v);collect_term(e);collect_env(k);sused.add(s)
        for i in need(term(e)):
            collect_value(ctx,env(k)[i])
        if dom is not None:collect_value(ctx,dom)
    valuekeys.add(key);vorder.append(key)
for id,e,en,s,ctx,v in cc:
    collect_term(e);collect_env(en);sused.add(s);collect_value(ctx,v)
    for i in need(term(e)):collect_value(ctx,env(en)[i])
for id,e,en,s,ctx,v in bc:
    collect_term(e);collect_env(en);sused.add(s);collect_value(ctx,v)
for id,clo,arg,p,v,ctx in ic:
    collect_value(ctx,clo);collect_value(ctx,arg);collect_value(ctx,v);collect_env(p)
def rl(l):
    if l[0]=="zero":return ".zero"
    if l[0]=="param":return f"(.param {l[1]})"
    return f"(.{l[0]} "+" ".join(rl(x) for x in l[1:])+")"
def rls(ls):return "["+",".join(rl(l) for l in ls)+"]"
def rs(xs):return "["+",".join("none" if x is None else f"some {x}" for x in xs)+"]"
def rn(n):
    tag,e,kept,s,dom=clnodes[n]
    return f"⟨.{tag.lower()},{e},{kept},{s},"+("none" if dom is None else f"some {dom}")+"⟩"
def tr(e):
    cl,k,t,*r=terms[e]
    if t=="bvar":n=f".bvar {r[0]}"
    elif t=="sort":n=f".sort {rl(lvl(int(r[0])))}"
    elif t=="const":n=f".const {chr(96)}{name(int(r[0]))} {rls([lvl(x) for x in csv(r[1])])}"
    elif t=="nat":n=f".nat {r[0]}"
    else:n=f".{t} {r[0]} {r[1]}"
    return f"⟨{e},{'true' if cl=='1' else 'false'},{k},{n}⟩"
def er(e):
    t,*r=envrows[e]
    if t=="empty":n=".empty"
    elif t=="run":length,b,pre=r;n=f".run {rs(slots(pre))} {envmap[int(b)]} {length}"
    elif t=="dense":
        length,tail,sid,past,pre=r
        sk="none" if sid=="-" else f"(some ({envmap[int(sid)]},{past}))"
        n=f".dense {rs(slots(pre))} {envmap[int(tail)]} {length} {sk}"
    elif t=="sparse":
        length,words,sv=r;length=int(length);words=csv(words);sv=slots(sv)
        mask=[bool((words[i//64]>>(i%64))&1) if i//64<len(words) else False for i in range(length)]
        n=f".sparse [{','.join('true' if v else 'false' for v in mask)}] {sv} {length}"
    return f"⟨{envmap[e]},{e},{n},{rs(env(e))}⟩"
def vr(ctx,v):
    t,o,bind,a,b,c,d=vs[v];a,b,c,d=map(int,(a,b,c,d))
    if t=="FVar":n=".fvar"
    elif t=="Sort":n=f".sort {rl(lvl(a))}"
    elif t=="Const":n=f".const {chr(96)}{name(a)} {rls([lvl(x) for x in us[v]])}"
    elif t=="Nat":n=f".small {a} {b}"
    elif t=="NatBig":n=f".large {big[v]}"
    elif t=="App":
        h,total,prev,own=parts[v];n=f".app {h} {total} "+("none" if prev is None else f"(some {prev})")+f" {own}"
    elif t in ("Lam","Pi"):n=f".closure {rn(v)}"
    else:raise ValueError(t)
    return f"⟨{ctx},{v},{n}⟩"
def chunked(f,base,type_,rows):
    for i in range(0,len(rows),64):
        f.write(f"def {base}{i//64} : List {type_} := [\n"+",\n".join("  "+x for x in rows[i:i+64])+"\n]\n")
    f.write(f"def {base} : List {type_} := ["+",".join(f"{base}{i//64}" for i in range(0,len(rows),64))+"].flatten\n")
with out.open("w",encoding="utf-8",newline="\n") as f:
    f.write("import ScopedValue\nimport EnvArena\nimport RawSyntax\nimport ClosureLink\nopen Lean4Lean CompactDependent ClosureMachine\nnamespace ActualClosure\n")
    chunked(f,"tr","RawSyntax.Row",[tr(e) for e in torder])
    chunked(f,"er","EnvArena.Row",[er(e) for e in eorder])
    chunked(f,"vr","ScopedValue.Row",[vr(c,v) for c,v in vorder])
    chunked(f,"ss","(Nat×List VLevel)",[f"({s},{rls(subenv(s))})" for s in sorted(sused)])
    chunked(f,"cx","(Nat×List Nat)",[f"({c},{ctxs[c]})" for c in sorted(cused)])
    chunked(f,"cn","(Nat×ClosureNode)",[f"({n},{rn(n)})" for n in sorted(clused)])
    chunked(f,"cc","(Nat×Key×Nat)",[f"({i},⟨{e},{en},{s},{c}⟩,{v})" for i,e,en,s,c,v in cc])
    chunked(f,"bc","(Nat×Key×Nat)",[f"({i},⟨{e},{en},{s},{c}⟩,{v})" for i,e,en,s,c,v in bc])
    chunked(f,"ic","(Nat×InstKey)",[f"({i},⟨{clo},{arg},{push},{v},{c}⟩)" for i,clo,arg,push,v,c in ic])
    chunked(f,"links","(Nat×Nat)",[f"({c},{i})" for c,i in pairs])
    f.write("""
def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def actualObs : Option Obs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := (er.map EnvArena.Row.rawId).toArray
  let et:=fun raw => do let i←envIds.toList.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,et,lookup cx⟩
  let vs←ScopedValue.decode tab vr []
  return ⟨tab.terms,tab.subs,tab.envs,ScopedValue.readVal vs,lookup cn⟩
def runActual : Option (Nat×Nat×Nat×Nat) := do
  let o←actualObs
  let cs←cc.mapM fun (id,k,v)=>do return (id,←checkClosure o k v)
  let bs←bc.mapM fun (id,k,v)=>do return (id,←checkBVar o k v)
  let ins←ic.mapM fun (id,k)=>do return (id,←checkInst o k)
  let okLinks := links.filter fun (a,b) =>
    match lookup cs a,lookup ins b with
    | some c,some i =>
      match bodyOf c.node c.view with
      | some body => decide (i.key.clo=c.out ∧ i.key.ctx=c.key.ctx)
      | none=>false
    | _,_=>false
  return (cs.length,bs.length,ins.length,okLinks.length)
#eval runActual
end ActualClosure
""")
summary={"traceSha256":hashlib.sha256(path.read_bytes()).hexdigest(),"rawEnvNodes":len(envrows),"envKinds":dict(collections.Counter(r[0] for r in envrows.values())),"allSourceEnvGetRowsExactAgainstRawDerivation":True,"contexts":len(ctxs),"closureEvalFrames":len(eb),"instFrames":len(ib),"counts":{str(k):v for k,v in counts.items()},"selected":{"closure":len(cc),"bvar":len(bc),"inst":len(ic),"linked":len(pairs),"terms":len(torder),"envs":len(eorder),"values":len(vorder),"substitutions":len(sused),"contexts":len(cused)},"rawClosureEvents":[x[0] for x in cc],"rawBVarEvents":[x[0] for x in bc],"rawInstEvents":[x[0] for x in ic],"linkedEventIDs":pairs}
out.with_suffix(".json").write_text(json.dumps(summary,indent=2),encoding="utf-8")
print(json.dumps({k:v for k,v in summary.items() if not k.startswith("raw") and k!="linkedEventIDs"},indent=2))