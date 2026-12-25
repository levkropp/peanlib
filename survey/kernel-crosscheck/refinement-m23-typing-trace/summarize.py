from collections import Counter,defaultdict
from pathlib import Path
p=Path(__file__).with_name("fresh.trace")
frames={}; children=defaultdict(list); counts=Counter(); success=Counter(); roots=[]; tags=Counter(); last=None
for line in p.read_text().splitlines():
 q=line.split();counts[q[0]]+=1
 if q[0]=='V':tags[q[2]]+=1
 if q[0]=='B':
  i,b,mode,l,r,ctx=q[1:];frames[i]={'mode':mode,'lhs':l,'rhs':r,'ctx':ctx,'marks':[]}
  children[b].append(i)
 if q[0]=='K':frames[q[1]]['marks'].append(q[2])
 if q[0]=='D':
  i,mode,r=q[1:]; f=frames[i]; f['res']=r
  if (mode=='T' and r!='-') or (mode!='T' and r=='1'):
   success[mode,f['marks'][-1] if f['marks'] else '-']+=1
 if q[0]=='F':roots.append(q[1:])
print(counts); print(success);print(tags);print('roots',roots);print('root frames',[(i,frames[i]) for i in children['0']])
