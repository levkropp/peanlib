from pathlib import Path
p=Path(__file__).with_name("fresh.trace"); vals={};spines={};fs={};ps=[]
for line in p.open():
 q=line.split()
 if q[0]=='V':vals[int(q[1])]=q[2:]
 if q[0]=='S':spines[int(q[1])]=[int(x) for x in q[2].split(",")]
 if q[0]=='B':fs[int(q[1])]=q[2:]
 if q[0]=='P':ps.append([int(x) for x in q[1:]])
def simple(i,depth=0):
 if depth>3 or i not in vals:return None
 t,o,b,a,x,c,d=vals[i]
 if o!='0':return None
 if t in ['Sort','Const','Nat']:return (t,a,x)
 if t=='App':
  h=simple(int(a),depth+1); args=[simple(x,depth+1) for x in spines[i]]
  if h and all(args):return ('App',h,args)
for id,a,t,d in ps:
 if t==d and fs[id][-1]=='-' and simple(a) and simple(t):
  print(id,a,t,d,simple(a),simple(t))
  if a>125 and t>125:break
