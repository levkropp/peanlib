from pathlib import Path
import random,subprocess,tempfile,json
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).parent.resolve()
rng=random.Random(83756)
def n(x): return ('n',x)
def z(): return (1,)
def var(i):return (0,n(i))
def s(a):return (2,a)
def add(a,b):return (3,a,b)
def mul(a,b):return (4,a,b)
def eq(a,b):return (6,a,b)
def bot():return (5,)
def imp(a,b):return (8,a,b)
def alln(p):return (9,p)
def alls(p):return (10,p)
def law(t):return (20,t)
def refl(a):return law((11,a))
def neg(p):return imp(p,bot())
def hyp():return (19,)
def intro(d):return (21,d)
def app(p,f,x):return (22,p,f,x)
def term(depth,vars=False):
    if depth==0:return var(rng.randrange(2)) if vars and rng.random()<.5 else z()
    k=rng.randrange(5)
    if k==0:return z()
    if k==1:return s(term(depth-1,vars))
    if k in (2,3):return (k+1,term(depth-1,vars),term(depth-1,vars))
    return var(rng.randrange(2)) if vars else z()
def encode(goal,d):
    rows=[];seen={}
    def emit(row):
        if row not in seen:seen[row]=len(rows);rows.append(row)
        return seen[row]
    def build(t):
        if t[0]=='n':return emit(f'N {t[1]}')
        code=emit(f'C {t[0]}')
        for a in t[1:]:
            ai=build(a);code=emit(f'A {code} {ai}')
        return code
    ti=build(goal);pi=build(d)
    return ('M12-CONSTRUCTOR-1 '+str(len(rows))+'\n'+'\n'.join(rows)+f'\nT {ti}\nP {pi}\n').encode()
pairs=[]
for k in range(12):
    a=term(3);b=term(3);p=eq(a,a);d=refl(a)
    laws=[(eq(a,a),refl(a)),
          (imp(eq(s(a),s(b)),eq(a,b)),law((12,a,b))),
          (neg(eq(s(a),z())),law((13,a))),
          (eq(add(a,z()),a),law((14,a))),
          (eq(add(a,s(b)),s(add(a,b))),law((15,a,b))),
          (eq(mul(a,z()),z()),law((16,a))),
          (eq(mul(a,s(b)),add(mul(a,b),a)),law((17,a,b)))]
    pairs += [(f'law{k}/{j}',g,d,True) for j,(g,d) in enumerate(laws)]
    pairs += [(f'intro{k}',imp(p,p),intro(hyp()),True),
              (f'app{k}',p,app(p,intro(hyp()),d),True),
              (f'dne{k}',p,(23,intro(app(p,hyp(),d))),True),
              (f'bad-app{k}',p,app(bot(),intro(hyp()),d),False),
              (f'wrong-law{k}',bot(),d,False)]
p=eq(var(0),var(0));r=eq(s(var(0)),s(var(0)))
pairs += [('genN',alln(p),(24,refl(var(0))),True),('specN',eq(s(z()),s(z())),(26,p,s(z()),(24,refl(var(0)))),True),
          ('subst',eq(z(),z()),(28,p,z(),z(),refl(z()),refl(z())),True),
          ('ind',imp(eq(z(),z()),imp(alln(imp(p,r)),alln(p))),(29,p),True),
          ('hole',eq(z(),z()),(18,),False),('genS',alls(p),(25,refl(var(0))),False),
          ('specS',eq(z(),z()),(27,p,n(0),(25,refl(var(0)))),False),
          ('comp',eq(z(),z()),(30,p),False),('free-var',eq(var(0),var(0)),refl(var(0)),False),
          ('mem', (7,z(),n(0)),refl(z()),False)]
def run_case(entry):
    label,g,d,expected=entry;blob=encode(g,d)
    with tempfile.TemporaryDirectory() as td:
        f=Path(td)/'input';f.write_bytes(blob)
        results=[]
        for cmd in ([root/'cake-x64/checker.cake'],[root/'lean-native/lean-checker',f]):
            proc=subprocess.run(cmd,input=blob,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            actual=proc.stdout==b'ACCEPT\n'; assert proc.returncode==0 and actual==expected,(label,proc.stdout,proc.stderr,expected)
            results.append(actual)
    return label,results
with ThreadPoolExecutor(max_workers=2) as e: results=list(e.map(run_case,pairs))
report={'count':len(results),'positive':sum(x[1][0] for x in results),'negative':sum(not x[1][0] for x in results),'cases':dict(results)}
(root/'differential.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k!='cases'})
