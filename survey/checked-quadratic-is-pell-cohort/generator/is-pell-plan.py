from pathlib import Path
import json
w=Path(__file__).parent
v=lambda t:['v',t];c=lambda n:['c',n];add=lambda a,b:['add',a,b];sub=lambda a,b:['sub',a,b];mul=lambda a,b:['mul',a,b];neg=lambda a:['neg',a];d,x,y=map(v,['d','x','y']);norm=lambda x,y:sub(mul(x,x),mul(mul(d,y),y));N=norm(x,y)
claims=[[add(mul(x,x),mul(mul(d,y),neg(y))),N],[add(mul(x,neg(y)),mul(y,x)),c(0)],[add(mul(x,x),mul(mul(d,neg(y)),y)),N],[add(mul(x,y),mul(neg(y),x)),c(0)],[norm(x,neg(y)),N]]
(w/'is-pell-plan.json').write_text(json.dumps(dict(batch='is_pell',claims=claims),indent=2)+'\n')
