from pathlib import Path
import json
w=Path(__file__).parent
rows=[]
v=lambda x:['v',x]
def scalar(name,ty,expr):rows.append(dict(source='Zsqrtd.'+name,alias=name,type=ty,pair=False,components=[[v(expr),v(expr)]],indices=[0]))
def pair(name,ty,x,y):rows.append(dict(source='Zsqrtd.'+name,alias=name,type=ty,pair=True,components=[[v(x),v(x)],[v(y),v(y)]],indices=[0,0]))
for op,x,y in [('zero','0','0'),('one','1','0'),('sqrtd','0','1')]:
 for side,e in [('re',x),('im',y)]:scalar(side+'_'+op,'{d:Int} : (q'+op+' d).'+side+' = '+e,'('+e+':Int)')
for op,ty,cast in [('ofInt','(n:Int)','qint d n'),('intCast','(n:Int)','qint d n'),('natCast','(n:Nat)','qnat d n')]:
 scalar('re_'+op,'{d:Int} '+ty+' : ('+cast+').re='+('Int.ofNat n' if op=='natCast' else 'n'),('Int.ofNat n' if op=='natCast' else 'n'))
 scalar('im_'+op,'{d:Int} '+ty+' : ('+cast+').im=0','(0:Int)')
for op,l,r,expr in [('add','qadd z w','z.re+w.re','z.im+w.im'),('mul','qmul z w','z.re*w.re+d*z.im*w.im','z.re*w.im+z.im*w.re'),('sub','qsub z w','z.re-w.re','z.im-w.im')]:
 for side,e in [('re',r),('im',expr)]:scalar(side+'_'+op,'{d:Int} (z w:Zsqrtd d) : ('+l+').'+side+'='+e,e)
for side in ['re','im']:
 scalar(side+'_neg','{d:Int} (z:Zsqrtd d) : (qneg z).'+side+'=-z.'+side,'-z.'+side)
 scalar(side+'_star','{d:Int} (z:Zsqrtd d) : (qstar z).'+side+'='+('z.re' if side=='re' else '-z.im'),('z.re' if side=='re' else '-z.im'))
pair('add_def','{d:Int} (x y x\' y\':Int) : qadd (⟨x,y⟩:Zsqrtd d) ⟨x\',y\'⟩=⟨x+x\',y+y\'⟩',"x+x'","y+y'")
pair('star_mk','{d:Int} (x y:Int) : qstar (⟨x,y⟩:Zsqrtd d)=⟨x,-y⟩','x','-y')
scalar('norm_def','{d:Int} (n:Zsqrtd d) : qnorm n=n.re*n.re-d*n.im*n.im','n.re*n.re-d*n.im*n.im')
def parse(e):
 if e=='(0:Int)':return ['c',0]
 if e=='(1:Int)':return ['c',1]
 for i in range(len(e)-1,0,-1):
  if e[i] in '+-':return ['add' if e[i]=='+' else 'sub',parse(e[:i]),parse(e[i+1:])]
 for i in range(len(e)-1,0,-1):
  if e[i]=='*':return ['mul',parse(e[:i]),parse(e[i+1:])]
 if e.startswith('-'):return ['neg',parse(e[1:])]
 return ['v',e]
claims=[]
for row in rows:
 row['indices']=[]
 for component in row['components']:
  component[0]=parse(component[0][1]);component[1]=parse(component[1][1]);row['indices'].append(len(claims));claims.append(component)
(w/'projection-structured-plan.json').write_text(json.dumps(dict(batch='projection_structured',rows=rows,claims=claims),indent=2)+'\n')
print(len(rows),len(claims))
