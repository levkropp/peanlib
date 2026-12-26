from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text(encoding="utf-8")
s=s.replace('B={};D={};FC={};K={};du=[];ir=[]','B={};D={};FC={};K={};du=[];ir=[];P={};post=[];HF=None;VF=None;H={};M={}')
s=s.replace('elif t=="D":put(D,int(q[1]),q[2:])','elif t=="D":put(D,int(q[1]),q[2:]);post.append(int(q[1]))')
s=s.replace('elif t=="FC":','elif t=="P":put(P,int(q[1]),tuple(map(int,q[2:])))\n elif t=="H":put(H,int(q[1]),tuple(map(int,q[2:])))\n elif t=="M":put(M,int(q[1]),tuple(map(int,q[2:])))\n elif t=="HF":HF=tuple(map(int,q[1:]))\n elif t=="VF":VF=tuple(map(int,q[1:]))\n elif t=="FC":')
# H and M can repeat on other frames; actual one unique? exact per slot check put.
insert='''
# Whole genuine source-frame coverage; closed only and exact actual successful outputs.
assert len(B)==len(D)==len(FC)==372
assert len(post)==len(set(post))==372
from collections import Counter
assert Counter(v[1] for v in B.values())=={"T":142,"A":105,"E":75,"C":50}
assert all(FC[i]==0 and B[i][-1]=="-" for i in B)
children={i:[] for i in B}
roots=[]
for i,b in B.items():
    p=int(b[0])
    if p:children[p].append(i)
    else:roots.append(i)
assert len(roots)==2
for i in post:
    parent,mode,l,r,ctx=B[i];l,r=int(l),int(r)
    assert all(post.index(j)<post.index(i) for j in children[i])
    assert D[i][0]==mode
    result=int(D[i][1])
    cv(l)
    if mode=="T":
        cv(result)
    else:
        assert result==1
        cv(r)
    if mode=="A":
        arg,actual,domain=P[i];assert (arg,domain)==(l,r)
        cv(actual)
if HF is None or VF is None:raise ValueError("missing exact target header/value")
n,ty,t,sort=HF
nn,tty,pv,t2,v,inf=VF
assert (n,ty,t)==(nn,tty,t2)
assert wn[n]==("GenuineReceipt","directProof") and inf==t
assert len(roots)==2 and B[roots[0]][1:3]==["T",str(t)] and D[roots[0]]==["T",str(sort)]
assert B[roots[1]][1:3]==["T",str(v)] and D[roots[1]]==["T",str(inf)]
ct(ty);ct(pv);cv(t);cv(sort);cv(v);cv(inf)
'''
s=s.replace('def tcode(i):',insert+'\ndef tcode(i):')
# source data writes frame rows and original target binding
s=s.replace('s="import StockSource\\nopen Lean StockSource\\nnamespace GenuineData\\n"','s="import WholeSource\\nopen Lean StockSource WholeSource\\nnamespace WholeData\\n"')
start=s.index('s+=arr("frames"')
end=s.index('out.write_text',start)
s=s[:start]+'''def frame(i):
    parent,mode,l,r,_=B[i];l,r=int(l),int(r);z=int(D[i][1])
    actual=P[i][1] if mode=="A" else 0
    return f"⟨{i},{parent},.{mode},{l},{r},{z},{actual},{nats(children[i])}⟩"
s+=arr("frames","Frame",map(frame,post))
s+=f"def target : Target := ⟨{namecode(n)},{ty},{pv},{t},{v},{sort},{inf},{roots[0]},{roots[1]}⟩\\n"
s+="end WholeData\\n"
'''+s[end:]
s=s.replace('"frames":[(f,B[f],K[f][-1]) for f in [95,123]]','"frames":len(post),"modes":dict(Counter(v[1] for v in B.values())),"targetHeader":HF,"targetValue":VF')
out=Path(sys.argv[2]);out.write_text(s,encoding="utf-8")
