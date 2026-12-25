from pathlib import Path
import json
w=Path(__file__).parent
v=lambda x:['v',x];c=lambda x:['c',x];add=lambda a,b:['add',a,b];mul=lambda a,b:['mul',a,b];neg=lambda x:['neg',x];rows=[]
A,B,C,D=map(v,['sx a','sy a','sx b','sy b']);d=v('d')
def scalar(name,ty,l,r):rows.append(dict(source='Pell.Solution₁.'+name,alias=name,type=ty,components=[[l,r]],pair=False))
def pair(name,ty,l,r):rows.append(dict(source='Pell.Solution₁.'+name,alias=name,type=ty,components=list(map(list,zip(l,r))),pair=True))
scalar('x_one','{d:Int} : (qone d).re=1',c(1),c(1));scalar('y_one','{d:Int} : (qone d).im=0',c(0),c(0))
scalar('x_mul','{d:Int} (a b:Sol d) : px a b=sx a*sx b+d*(sy a*sy b)',add(mul(A,C),mul(mul(d,B),D)),add(mul(A,C),mul(d,mul(B,D))))
scalar('y_mul','{d:Int} (a b:Sol d) : py a b=sx a*sy b+sy a*sx b',add(mul(A,D),mul(B,C)),add(mul(A,D),mul(B,C)))
scalar('x_inv','{d:Int} (a:Sol d) : ix a=sx a',A,A);scalar('y_inv','{d:Int} (a:Sol d) : iy a=-sy a',neg(B),neg(B));scalar('x_neg','{d:Int} (a:Sol d) : nx a=-sx a',neg(A),neg(A));scalar('y_neg','{d:Int} (a:Sol d) : ny a=-sy a',neg(B),neg(B))
x,y=map(v,['x','y']);bind='{d:Int} (x y:Int) (prop : Int.pow x 2-d*Int.pow y 2=1) : '
scalar('x_mk',bind+'(⟨x,y⟩:Zsqrtd d).re=x',x,x);scalar('y_mk',bind+'(⟨x,y⟩:Zsqrtd d).im=y',y,y);pair('coe_mk',bind+'(⟨x,y⟩:Zsqrtd d)=⟨x,y⟩',[x,y],[x,y]);
claims=[]
for row in rows:
 row['indices']=[]
 for component in row['components']:row['indices'].append(len(claims));claims.append(component)
(w/'pell-plan.json').write_text(json.dumps(dict(batch='pell',rows=rows,claims=claims),indent=2)+'\n')
print(len(rows),len(claims))
