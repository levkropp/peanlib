from pathlib import Path
import json,sys
# Render an independent first-order core syntax DAG directly from the released checked task.
for source,module in [('quadratic-negone-checked','QuadraticNegOneFormal'),('quadratic-neg-ratio-checked','QuadraticNegRatioFormal')]:
 p=Path('.work/quadratic-exact')/(module+'.lean'); task=json.loads((Path('.work')/source/'task.json').read_text())[1];assert task[0]=='imp';raw=task[2];nodes=[];ids={}
 def node(op,*args):
  k=' '.join(map(str,(op,*args)));i=ids.get(k)
  if i is None:i=len(nodes);nodes.append(k);ids[k]=i
  return i
 def sh(t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*[sh(x) for x in t[1:]]]
 def tm(t):
  if isinstance(t,int):
   i=node('z')
   for _ in range(t):i=node('s',i)
   return i
  op,*a=t
  if op=='v':return node('v','n'+str(a[0]))
  return node(op,*[tm(x) for x in a])
 def fm(f):
  if f=='bot':return node('bot')
  op,*a=f
  if op=='=':return node('=',tm(a[0]),tm(a[1]))
  if op=='imp':return node('imp',fm(a[0]),fm(a[1]))
  if op=='all':return node('all',fm(a[0]))
  if op=='not':return fm(['imp',a[0],'bot'])
  if op=='and':return fm(['not',['imp',a[0],['not',a[1]]]])
  if op=='iff':return fm(['and',['imp',a[0],a[1]],['imp',a[1],a[0]]])
  if op=='ex':return fm(['not',['all',['not',a[0]]]])
  if op in ['le','lt']:
   l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l;return fm(['ex',['=',['+',l,['v',0]],r]])
  raise ValueError(f)
 assert fm(raw)==len(nodes)-1
 s=p.read_text();b=s.index('theorem fullDerivation');a=s.find('def expectedFullTarget');a=b if a<0 else a;s=s[:a]+'def expectedFullTarget : Form := peanis_table% "'+'\n'.join(nodes)+'"\ntheorem fullTargetExact : fullTarget = expectedFullTarget := rfl\n'+s[b:];audit='#print axioms Peanlib.'+module+'.fullTargetExact';
 if audit not in s:s=s.replace('#print axioms Peanlib.'+module+'.fullDerivation',audit+'\n#print axioms Peanlib.'+module+'.fullDerivation')
 p.write_text(s);print(module,'rendered',len(nodes),'core syntax rows')
