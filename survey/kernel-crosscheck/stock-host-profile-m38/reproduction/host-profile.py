import os,subprocess,json,time,pathlib,hashlib,shutil,re
P=pathlib.Path(r'C:\Users\Med\peanlib'); R=pathlib.Path(__file__).resolve().parent
B=pathlib.Path(r'C:\Users\Med\peanis\.lake\build\bin\peanis.exe')
mathroot=r'C:\Users\Med\landau-windows\lean\.lake\packages\mathlib'
workspace=r'C:\Users\Med\landau-windows\lean'
env={**os.environ,'LEAN_PATH':'','LEAN_SRC_PATH':'','MATHLIB_ROOT':mathroot,'MATHLIB_WORKSPACE':workspace,'PEANIS_FAST_ROOT_V3':str(R)}
specs=[
('checked-quadratic-pell-polynomial-cohort','Pell.x_sub_y_dvd_pow_lem',['QuadDifference','QuadSigned','QuadSemantic','QuadSupport','PellPolynomialSupport'],'GroupedPort','GroupedFreshRaw'),
('checked-odd-square-cohort','Nat.eight_dvd_sq_sub_one_of_odd',['OddSquareSupport'],'OddSquarePort_nat_eight_dvd','OddSquareFresh_nat_eight_dvd'),
('checked-quadratic-pell-second-recurrence-cohort','Pell.pellZd_succ_succ',['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSecondSupport'],'GroupedPort','GroupedFreshNormalized')]
def run(cmd,cwd,e):
 t=time.perf_counter();p=subprocess.run(cmd,cwd=cwd,env=e,capture_output=True,timeout=300);dt=time.perf_counter()-t
 assert p.returncode==0,(cmd,p.returncode,p.stdout[-800:],p.stderr[-400:])
 return p,dt
def txt(b):return b.decode('utf8').replace('\r\n','\n')
mathpath,_=run(['node','--input-type=module','-e',"import {checkout,environment} from './survey/workspace.mjs';console.log(environment(checkout(),false).LEAN_PATH)"],P,env)
mathpath=txt(mathpath.stdout).strip()
data=json.loads((R/'profile-results.json').read_text(encoding='utf8'))
out=json.loads((R/'profile-full-results.json').read_text(encoding='utf8')) if (R/'profile-full-results.json').exists() else []
for row in data:
 if any(x['label']==row['label'] and x['round']==row['round'] for x in out): continue
 label=row['label']; repeat=row['round']; spec=next(s for s in specs if s[0]==label);_,name,support,port,fresh=spec
 src=P/'survey'/label/'evidence'; d=R/'profile'/label/f'round-{repeat}'
 local={**env,'LEAN_PATH':str(d)}
 host={**env,'LEAN_PATH':str(d)+os.pathsep+mathpath}
 report=json.loads((d/'producer.json').read_text(encoding='utf8'))
 check,preflight=run([str(B),'check',str(src/'proof.json'),str(src/'task.json')],B.parent.parent.parent.parent,env)
 assert json.loads(check.stdout)==report['checked']
 audit,recorded=run(['node','tools/audit-source-certificates.mjs','--mode','source-host-records','--name',name],P,env)
 assert json.loads(audit.stdout)['ok']
 (d/'source-record.json').write_bytes(audit.stdout)
 stages={}
 def compile(mod,e,save=True,logs=True):
  f=mod+'.lean'; shutil.copyfile(src/f,d/f)
  cmd=['lean','-M','3072','--root=.']+(['-o',mod+'.olean'] if save else [])+[f]
  p,dt=run(cmd,d,e)
  assert not p.stderr,(mod,p.stderr[:300])
  (d/(mod+'.log')).write_bytes(p.stdout)
  expected=src/(mod+'.audit.txt')
  if logs and expected.exists(): assert re.sub(r'^.*?[\\/]([^\\/\n]+\.lean:)',r'\1',txt(p.stdout).strip(),flags=re.M)==re.sub(r'^.*?[\\/]([^\\/\n]+\.lean:)',r'\1',txt(expected.read_bytes()).strip(),flags=re.M),(mod,txt(p.stdout)[:600],txt(expected.read_bytes())[:600])
  return dt
 if (src/'Arithmetic.lean').exists():
  stages['arithmetic_s']=compile('Arithmetic',local)
  arith=json.loads((src/'arithmetic.json').read_text(encoding='utf8'))
  assert all('does not depend on any axioms' in x for x in (d/'Arithmetic.log').read_text(encoding='utf8').splitlines() if x)
 for mod in support: stages[mod+'_s']=compile(mod,host)
 stages['port_s']=compile(port,host)
 stages['fresh_s']=compile(fresh,host,False)
 row={**row,'name':name,'preflight_s':preflight,'recorded_source_audit_s':recorded,**stages}
 row['fresh_source_pipeline_s']=sum(v for k,v in stages.items())
 row['total_profiled_s']=row['sum_s']+preflight+recorded+row['fresh_source_pipeline_s']
 out.append(row)
 print(json.dumps(row),flush=True)
 (R/'profile-full-results.json').write_text(json.dumps(out,indent=2),encoding='utf8')