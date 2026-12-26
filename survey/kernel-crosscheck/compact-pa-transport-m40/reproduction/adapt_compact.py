from pathlib import Path
from functools import lru_cache
import json, hashlib, sys
wire,trace,out=map(Path,sys.argv[1:4]); family=sys.argv[4] if len(sys.argv)>4 else "Second"; targetNamespace="GenuineReceipt" if family=="First" else "SecondReceipt"
W=[json.loads(l) for l in wire.open(encoding="utf-8")]
wn={0:()};wl={0:("zero",)};we={};defs={};recs={};ctors={}
for d in W:
 if "in" in d:
  i=d["in"]
  if "str"in d:x=d["str"];wn[i]=wn[x["pre"]]+(x["str"],)
  elif "num"in d:x=d["num"];wn[i]=wn[x["pre"]]+(x["i"],)
  else:raise ValueError(d)
 if "il"in d:
  i=d["il"];k=next(k for k in d if k!="il");x=d[k];wl[i]=(k,*([x] if isinstance(x,int) else x))
 if "ie"in d:
  i=d["ie"];k=next(k for k in d if k!="ie");we[i]=(k,d[k])
 if "def"in d:defs[d["def"]["name"]]=d["def"]
 if "inductive"in d:
  for x in d["inductive"]["recs"]:recs[x["name"]]=x
  for x in d["inductive"]["ctors"]:ctors[x["name"]]=x
N={};L={};V={};U={};S={};YX={};YL={};YE={};YO={};ZU={};YW={};B={};D={};FC={};YC={};K={};du=[];ir=[];P={};post=[];HF=None;VF=None;H={};M={}
def put(m,k,v):
 assert k not in m or m[k]==v,(k,m.get(k),v)
 m[k]=v
def csv(x):return [] if x=="-" else [int(k) for k in x.split(",")]
def slots(x):return [] if x=="-" else [None if i=="u" else int(i) for i in x.split(",")]
for l in trace.open(encoding="utf-8"):
 q=l.split()
 if not q:continue
 t=q[0]
 if t=="N":
  i=int(q[1]);r=q[2:]
  v=() if r==["anon"] else N[int(r[1])]+(bytes.fromhex(r[2]).decode() if r[0]=="str" else int(r[2]),)
  if i in wn:assert wn[i]==v
  put(N,i,v)
 elif t=="L":put(L,int(q[1]),q[2:])
 elif t=="V":put(V,int(q[1]),q[2:])
 elif t=="U":put(U,int(q[1]),csv(q[2]))
 elif t=="S":put(S,int(q[1]),csv(q[2]))
 elif t=="YX":put(YX,int(q[1]),q[2:])
 elif t=="YL":put(YL,int(q[1]),q[2:])
 elif t=="YE":put(YE,int(q[1]),q[2:])
 elif t=="YO":put(YO,int(q[1]),(int(q[2]),slots(q[3])))
 elif t=="ZU":put(ZU,int(q[1]),(csv(q[2]),csv(q[3])))
 elif t=="YW":put(YW,int(q[1]),(int(q[2]),int(q[3]),None if q[4]=="-" else int(q[4]),csv(q[5])))
 elif t=="B":put(B,int(q[1]),q[2:])
 elif t=="D":put(D,int(q[1]),q[2:]);post.append(int(q[1]))
 elif t=="P":put(P,int(q[1]),tuple(map(int,q[2:])))
 elif t=="H":put(H,int(q[1]),tuple(map(int,q[2:])))
 elif t=="M":put(M,int(q[1]),tuple(map(int,q[2:])))
 elif t=="HF":HF=tuple(map(int,q[1:]))
 elif t=="VF":VF=tuple(map(int,q[1:]))
 elif t=="YC":put(YC,int(q[1]),csv(q[2]))
 elif t=="FC":put(FC,int(q[1]),int(q[2]))
 elif t=="K":K.setdefault(int(q[1]),[]).append(q[2:])
 elif t=="DU":du.append(tuple(map(int,q[1:])))
 elif t=="IR":ir.append(q[1:])
def name(i):return N.get(i,wn.get(i))
def namecode(i):
 n=name(i);assert n is not None,i
 s="Name.anonymous"
 for k in n:
  s=f"(.str {s} {json.dumps(k,ensure_ascii=False)})" if isinstance(k,str) else f"(.num {s} {k})"
 return s
@lru_cache(None)
def wlevel(i):
 k,*xs=wl[i]
 if k=="zero":return ("zero",)
 if k=="param":return ("param",wn[xs[0]])
 return (k,*(wlevel(x) for x in xs))
@lru_cache(None)
def level(i):
 k,*xs=L[i]
 if k=="zero":r=("zero",)
 elif k=="param":r=("param",name(int(xs[0])))
 else:r=(k,*(level(int(x)) for x in xs))
 if i in wl:assert wlevel(i)==r,(i,wlevel(i),r)
 return r
def ncode(n):
 s="Name.anonymous"
 for k in n:s=f"(.str {s} {json.dumps(k,ensure_ascii=False)})" if isinstance(k,str) else f"(.num {s} {k})"
 return s
def lc(x):
 k,*xs=x
 if k=="zero":return ".zero"
 if k=="param":return f"(.param {ncode(xs[0])})"
 return f"(.{k} "+" ".join(lc(a) for a in xs)+")"
def lcs(xs):return "["+",".join(lc(x) for x in xs)+"]"
def ncs(xs):return "["+",".join(namecode(i) for i in xs)+"]"
def nats(xs):return "["+",".join(map(str,xs))+"]"
def os(xs):return "["+",".join("none" if x is None else f"some {x}" for x in xs)+"]"
@lru_cache(None)
def need(i):
 k,x=we[i]
 if k=="bvar":r={x}
 elif k=="app":r=need(x["fn"])|need(x["arg"])
 elif k in ("lam","forallE"):r=need(x["type"])|{j-1 for j in need(x["body"]) if j>0}
 elif k=="proj":r=need(x["struct"])
 elif k in ("const","sort","natVal"):r=set()
 else:raise ValueError((i,k))
 if i in YX:
  cl,ran,t,*p=YX[i];assert (cl=="1")== (not r) and int(ran)==(max(r)+1 if r else 0)
  if k=="proj":assert t=="unsupported" and p==["Proj"]
  elif k=="forallE":assert t=="pi" and list(map(int,p))==[x["type"],x["body"]]
  elif k=="lam":assert t=="lam" and list(map(int,p))==[x["type"],x["body"]]
  elif k=="app":assert t=="app" and list(map(int,p))==[x["fn"],x["arg"]]
  elif k=="const":assert t=="const" and name(int(p[0]))==wn[x["name"]] and [level(j) for j in csv(p[1])]==[wlevel(j) for j in x["us"]]
  elif k=="sort":assert t=="sort" and level(int(p[0]))==wlevel(x)
  elif k=="natVal":assert t=="nat" and int(p[0])==int(x)
  elif k=="bvar":assert t=="bvar" and int(p[0])==x
 return r
tids=set();to=[]
def ct(i):
 if i in tids:return
 assert i in we,("not original stock source ExprId",i)
 k,x=we[i];need(i)
 if k=="app":ct(x["fn"]);ct(x["arg"])
 elif k in ("lam","forallE"):ct(x["type"]);ct(x["body"])
 elif k=="proj":ct(x["struct"])
 tids.add(i);to.append(i)
eids={};eo=[]
def ce(i):
 if i in eids:return
 k,*r=YE[i]
 if k=="run":ce(int(r[1]))
 elif k=="dense":
  ce(int(r[1]))
  if r[2]!="-":ce(int(r[2]))
 elif k not in ("empty","sparse"):raise ValueError(k)
 eids[i]=len(eo);eo.append(i)
vids=set();vo=[];needed_sub=set()
def cv(i):
 if i in vids:return
 t,o,b,a,d,c,x=V[i]
 assert o=="0",(i,t,"open")
 if t=="App":
  h=int(a);args=S[i]
  assert len(args)==int(c)
  if i in YW:
   hh,total,prev,own=YW[i];assert hh==h and total==len(args)
   if prev is None:assert own==args and total<=32
   else:assert S[prev]+own==args
  cv(h)
  for u in args:cv(u)
 elif t in ("Lam","Pi"):
  q,e,env,sub,dom=YL[i];assert q==t and (int(e),int(env),int(sub))==(int(a),int(d),int(c))
  e,env,sub=map(int,[e,env,sub]);ct(e);ce(env);needed_sub.add(sub)
  xs=YO[env][1]
  for k in sorted(need(e)):
   assert k<len(xs) and xs[k] is not None,(i,e,env,k,xs)
   cv(xs[k])
 elif t=="Proj":cv(int(c))
 elif t not in ("Nat","Const","Sort"):raise ValueError((i,V[i]))
 vids.add(i);vo.append(i)
def head(i):
 if V[i][0]=="App":return int(V[i][3]),S[i]
 return i,[]
def const(i):
 t,*r=V[i];assert t=="Const",(i,V[i]);return int(r[2]),U[i]
# General closed successful source-frame trace plus unsuccessful comparison
# probes discarded rather than treated as inequalities. Open successful
# identities only when both operands read back closed; actual typed local
# context source IDs and local types checked independently.
assert len(B)==len(D)==len(FC)
assert len(post)==len(set(post))==len(B)
from collections import Counter
children={i:[] for i in B};roots=[]
for i,b in B.items():
    p=int(b[0])
    if p:children[p].append(i)
    else:roots.append(i)
assert len(roots)==2
memo_refs={};marks={};loc={}
post_idx={i:k for k,i in enumerate(post)}
for i in post:
    parent,mode,l,r,ctx=B[i];l,r=int(l),int(r);cs=children[i];scope=FC[i]
    ls=[] if ctx=="-" else [tuple(map(int,x.split(":")))for x in ctx.split(",")]
    assert all(let==4294967295 for v,t,let in ls)
    assert YC[scope]==[v for v,t,let in ls] and len(set(YC[scope]))==len(YC[scope])
    loc[i]=[(v,t)for v,t,let in ls]
    for v,t in loc[i]:cv(t)
    assert all(post_idx[j]<post_idx[i] for j in cs) and D[i][0]==mode
    result=int(D[i][1])
    if mode in ("C","E") and result==0:
        marks[i]="failed_probe"
        continue
    cv(l)
    if mode=="T":
        assert scope==0
        cv(result)
        found=[m for m in K[i] if m[0] in ("type-node","type-cache") and list(map(int,m[1:]))==[l,result]]
        assert found,(i,K[i])
        marks[i]=found[-1][0]
    else:
        assert result==1
        cv(r)
    if mode=="A":
        assert scope==0
        arg,actual,domain=P[i];assert (arg,domain)==(l,r)
        cv(actual)
        assert len(cs)==(1 if actual==domain else 2)
        assert B[cs[0]][1:3]==["T",str(l)] and D[cs[0]]==["T",str(actual)]
        if actual!=domain: assert B[cs[1]][1:4]==["E",str(actual),str(domain)] and D[cs[1]]==["E","1"]
        marks[i]="argument"
    elif mode=="E":
        if l==r and not cs and K[i] and K[i][-1]==["id",str(l),str(r)]:
            marks[i]="identity"
        elif i in H:
            assert scope==0 and not cs and tuple(sorted([l,r]))==tuple(sorted(H[i]))
            old=[j for j in post if post_idx[j]<post_idx[i] and M.get(j) and tuple(sorted(M[j]))==tuple(sorted([l,r])) and D[j]==["E","1"]]
            assert old,(i,H[i])
            memo_refs[i]=old[-1];marks[i]="memo"
        else:
            assert scope==0 and len(cs)==1 and B[cs[0]][1:4]==["C",str(l),str(r)] and D[cs[0]]==["C","1"]
            marks[i]="core"
    elif mode=="C":
        assert scope==0 and K[i]
        marks[i]=K[i][-1][0]
    if scope!=0:assert mode=="E" and marks[i]=="identity"
if HF is None or VF is None:raise ValueError("missing exact target header/value")
n,ty,t,sort=HF
nn,tty,pv,t2,v,inf=VF
assert (n,ty,t)==(nn,tty,t2)
assert wn[n]==(targetNamespace,"directProof") and inf==t
assert len(roots)==2 and B[roots[0]][1:3]==["T",str(t)] and D[roots[0]]==["T",str(sort)]
assert B[roots[1]][1:3]==["T",str(v)] and D[roots[1]]==["T",str(inf)]
targetRows=[d["thm"] for d in W if "thm" in d and d["thm"]["name"]==n]
assert len(targetRows)==1 and targetRows[0]["type"]==ty and targetRows[0]["value"]==pv and targetRows[0]["levelParams"]==[]
ct(ty);ct(pv);cv(t);cv(sort);cv(v);cv(inf)
def tcode(i):
 k,x=we[i];bi=lambda y:"."+y["binderInfo"]
 if k=="bvar":s=f".bvar {x}"
 elif k=="sort":s=f".sort {lc(wlevel(x))}"
 elif k=="const":s=f".const {namecode(x['name'])} {lcs([wlevel(j) for j in x['us']])}"
 elif k=="natVal":s=f".nat {x}"
 elif k=="app":s=f".app {x['fn']} {x['arg']}"
 elif k in ("lam","forallE"):s=f".{'lam' if k=='lam' else 'pi'} {namecode(x['name'])} {x['type']} {x['body']} {bi(x)}"
 elif k=="proj":s=f".proj {namecode(x['typeName'])} {x['idx']} {x['struct']}"
 else:raise ValueError(k)
 return f"⟨{i},{s}⟩"
def ecode(i):
 k,*r=YE[i]
 if k=="empty":s=".empty"
 elif k=="run":length,base,pre=r;s=f".run {os(slots(pre))} {eids[int(base)]} {length}"
 elif k=="dense":
  length,tail,sid,past,pre=r
  skip="none" if sid=="-" else f"(some ({eids[int(sid)]},{past}))"
  s=f".dense {os(slots(pre))} {eids[int(tail)]} {length} {skip}"
 elif k=="sparse":
  length,ws,sv=r;length=int(length);words=csv(ws);mask=[bool((words[j//64]>>(j%64))&1) for j in range(length)]
  s=f".sparse [{','.join('true' if j else 'false' for j in mask)}] {nats(csv(sv))} {length}"
 else:raise ValueError(k)
 return f"⟨{eids[i]},{i},{s},{os(YO[i][1])}⟩"
def vcode(i):
 t,o,b,a,d,c,x=V[i]
 if t=="Const":s=f".const {namecode(int(a))} {lcs([level(j) for j in U[i]])}"
 elif t=="Sort":s=f".sort {lc(level(int(a)))}"
 elif t=="Nat":s=f".nat {int(a)+(int(d)<<32)}"
 elif t=="App":s=f".app {a} {nats(S[i])}"
 elif t in ("Lam","Pi"):s=f".closure {'true' if t=='Pi' else 'false'} {a} {d} {c}"
 elif t=="Proj":s=f".proj {namecode(int(a))} {d} {c}"
 else:raise ValueError(t)
 return f"⟨{i},{s}⟩"
def dcode(x):
 f,b,u,a,n,body,params,ls,args=x
 return f"⟨{f},{b},{u},{a},{namecode(n)},{body},{ncs(params)},{lcs([level(j) for j in ls])},{nats(args)}⟩"
def icode(x):
 f,b,rm,m,r,n,i,rr,rhs,outv,params,ls,h,major,aa,all_=x
 return f"⟨{f},{b},{rm},{m},{namecode(r)},{namecode(n)},{i},{rr},{rhs},{outv},{ncs(params)},{lcs([level(j) for j in ls])},{h},{major},{nats(aa)},{nats(all_)}⟩"
def arr(name,ty,rows):
    rows=list(rows); chunks=[rows[i:i+192] for i in range(0,len(rows),192)]
    if len(chunks)<=1:return f"def {name} : List {ty} := [\n"+",\n".join("  "+x for x in rows)+"\n]\n"
    out="";keys=[]
    for i,c in enumerate(chunks):
        k=f"{name}_{i}";keys.append(k);out+=f"def {k} : List {ty} := [\n"+",\n".join("  "+x for x in c)+"\n]\n"
    return out+f"def {name} : List {ty} := "+" ++ ".join(keys)+"\n"
s="import ClosedTraceSource\nopen Lean StockSource WholeSource\nnamespace "+family+"TraceData\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n"
s+=arr("terms","ExprRow",map(tcode,to))
s+=arr("envs","EnvArena.Row",map(ecode,eo))
s+=arr("values","ValueRow",map(vcode,vo))
s+=arr("subs","(Nat×(List Name×List Level))",[f"({j},({ncs(ZU[j][0])},{lcs([level(k) for k in ZU[j][1]])}))" for j in sorted(needed_sub)])

s+="def frames : List (Nat×Nat×Nat) := "+str([])+"\n" if False else ""
def frame(i):
    parent,mode,l,r,_=B[i];l,r=int(l),int(r);z=int(D[i][1])
    actual=P[i][1] if mode=="A" else 0
    ref="none" if i not in memo_refs else f"some {memo_refs[i]}"
    local="["+",".join(f"({u},{t})" for u,t in loc[i])+"]"
    return f"⟨{i},{parent},.{mode},{l},{r},{z},{actual},{nats(children[i])},{json.dumps(marks[i])},{ref},{FC[i]},{local}⟩"
s+=arr("frames","Frame",map(frame,post))
s+=f"def target : Target := ⟨{namecode(n)},{ty},{pv},{t},{v},{sort},{inf},{roots[0]},{roots[1]}⟩\n"
s+=arr("contexts","(Nat×List Nat)",[f"({i},{nats(ls)})" for i,ls in sorted(YC.items())])
s+="def data : Data := ⟨terms,envs,values,subs,frames,target,contexts⟩\nend "+family+"TraceData\n"
out.write_text(s,encoding="utf-8")
meta={"wireSha256":hashlib.sha256(wire.read_bytes()).hexdigest(),"traceSha256":hashlib.sha256(trace.read_bytes()).hexdigest(),"sourceRows":len(to),"envRows":len(eo),"valueRows":len(vo),"deltas":len(du),"iotas":len(ir),"failedProbes":sum(D[i][1]=="0" and B[i][1] in ("E","C") for i in B),"openSuccessfulIdentity":sum(FC[i]!=0 and D[i][1]=="1" for i in B),"frames":len(post),"modes":dict(Counter(v[1] for v in B.values())),"targetHeader":HF,"targetValue":VF}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8");print(json.dumps(meta,indent=2))

# Compact typed normalized transport, generated only after all exact
# existing source/native adapter validations. The receiver rechecks every
# schema tag/arity and the independently authorized source header+PA hint.
def jterm(i):
 k,x=we[i]
 if k in ("bvar","natVal"):v=["bvar" if k=="bvar" else "nat",int(x)]
 elif k=="sort":v=["sort",wlevel(x)]
 elif k=="const":v=["const",name(x["name"]),[wlevel(j) for j in x["us"]]]
 elif k=="app":v=["app",x["fn"],x["arg"]]
 elif k in ("lam","forallE"):v=["lam" if k=="lam" else "pi",name(x["name"]),x["type"],x["body"],x["binderInfo"]]
 elif k=="proj":v=["proj",name(x["typeName"]),x["idx"],x["struct"]]
 else:raise ValueError(k)
 return [i,v]
def jenv(i):
 k,*r=YE[i]
 if k=="empty":v=["empty"]
 elif k=="run":
  length,base,pre=r;v=["run",slots(pre),eids[int(base)],int(length)]
 elif k=="dense":
  length,tail,sid,past,pre=r;v=["dense",slots(pre),eids[int(tail)],int(length),None if sid=="-" else [eids[int(sid)],int(past)]]
 elif k=="sparse":
  length,ws,sv=r;length=int(length);words=csv(ws);mask=[bool((words[j//64]>>(j%64))&1) for j in range(length)]
  v=["sparse",mask,csv(sv),length]
 else:raise ValueError(k)
 return [eids[i],i,v,YO[i][1]]
def jvalue(i):
 t,o,b,a,d,c,x=V[i]
 if t=="Const":v=["const",name(int(a)),[level(j) for j in U[i]]]
 elif t=="Sort":v=["sort",level(int(a))]
 elif t=="Nat":v=["nat",int(a)+(int(d)<<32)]
 elif t=="App":v=["app",int(a),S[i]]
 elif t in ("Lam","Pi"):v=["closure",t=="Pi",int(a),int(d),int(c)]
 elif t=="Proj":v=["proj",name(int(a)),int(d),int(c)]
 else:raise ValueError(t)
 return [i,v]
def jframe(i):
 parent,mode,l,r,_=B[i]
 return [i,int(parent),mode,int(l),int(r),int(D[i][1]),P[i][1] if mode=="A" else 0,children[i],marks[i],memo_refs.get(i),FC[i],loc[i]]
compact=["peanis/native-bound-v1",meta["wireSha256"],meta["traceSha256"],
 [jterm(i) for i in to],[jenv(i) for i in eo],[jvalue(i) for i in vo],
 [[j,[[name(k) for k in ZU[j][0]],[level(k) for k in ZU[j][1]]]] for j in sorted(needed_sub)],
 [jframe(i) for i in post],[name(n),ty,pv,t,v,sort,inf,roots[0],roots[1]],
 [[i,ls] for i,ls in sorted(YC.items())]]
compact_path=out.with_suffix(".compact.json")
compact_path.write_text(json.dumps(compact,separators=(",",":"),ensure_ascii=False),encoding="utf-8")
print(json.dumps({"compactBytes":compact_path.stat().st_size,"compactSHA256":hashlib.sha256(compact_path.read_bytes()).hexdigest()}))
