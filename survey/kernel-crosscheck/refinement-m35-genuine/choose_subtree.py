import sys,json
from collections import defaultdict,Counter
f=sys.argv[1]; B={};D={};K=defaultdict(list);N={};V={};S={};IR=defaultdict(list);DU=defaultdict(list);U={};children=defaultdict(list)
for l in open(f,encoding="utf-8"):
 s=l.split()
 if not s:continue
 t=s[0]
 if t=="N":
  i=int(s[1]);N[i]=[] if s[2]=="anon" else N[int(s[3])]+[bytes.fromhex(s[4]).decode() if s[2]=="str" else s[4]]
 elif t=="V":V[int(s[1])]=s[2:]
 elif t=="S":S[int(s[1])]=list(map(int,s[2].split(","))) if s[2]!="-" else []
 elif t=="U":U[int(s[1])]=s[2]
 elif t=="B":
  i,p=int(s[1]),int(s[2]);B[i]=s[3:];children[p].append(i)
 elif t=="D":D[int(s[1])]=s[2:]
 elif t=="K":K[int(s[1])].append(s[2:])
 elif t=="IR":IR[int(s[1])].append(s[2:])
 elif t=="DU":DU[int(s[1])].append(s[2:])
def n(i):return ".".join(N.get(i,["?"]))
def v(i,d=1):
 x=V.get(i)
 if x is None:return str(i)
 t=x[0]
 if t=="Const":return n(int(x[3]))
 if t=="Nat":return "#"+x[3]
 if t=="App":
  return v(int(x[3]),0)+"("+",".join(v(j,d-1) if d>0 else str(j) for j in S[i])+")"
 return t+":"+str(i)
def tree(i):
 out=[i]
 for j in children[i]:out+=tree(j)
 return out
print("frames",len(B),"iota",sum(map(len,IR.values())),"du",sum(map(len,DU.values())))
for i,es in IR.items():
 if i==0:continue
 if not any(n(int(e[4])) in ("Peanis.Term.rec","Peanis.Form.rec") for e in es):continue
 sub=tree(i)
 if len(sub)>50:continue
 print("frame",i,"result",D.get(i),"size",len(sub),"B",B[i],"K",K[i][-1:] ,"iota",[ (n(int(e[4])),n(int(e[5])),e[2]!=e[3],e[1],e[2],e[3],e[9]) for e in es],"delta",[(v(int(d[1])),n(int(d[4])),v(int(d[3])))for d in DU[i]])
