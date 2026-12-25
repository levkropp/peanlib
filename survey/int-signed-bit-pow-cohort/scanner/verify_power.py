import json,pathlib,subprocess,os,concurrent.futures,time
P=pathlib.Path.cwd();w=P/'signed-pow-bit-next/auto';pe=P/'peanis-pinned/.lake/build/bin/peanis';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
for d in ('raw-replays','replays','verify','standalone-audit','evidence'):(w/d).mkdir(exist_ok=True)
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];env['LEAN_PATH']='';env['LEAN_SRC_PATH']='';env['PEANLIB_ROOT']=str(P/'peanlib-public')
suffix='\n'+(P/'peanlib-public/tools/PA.lean.inc').read_text()
def run(id):
 t=time.monotonic()
 try:
  task=w/'tasks'/f'{id}.json';proof=w/'proofs'/f'{id}.json'
  v=subprocess.run([pe,'verify',proof,task],env=env,capture_output=True,text=True,timeout=180);assert v.returncode==0,(v.stderr,v.stdout[:500])
  ver=json.loads(v.stdout);assert ver['ok'] and ver['kernel'];vf=w/'verify'/f'{id}.json';vf.write_text(v.stdout)
  raw=w/'raw-replays'/f'{id}.lean';r=subprocess.run([pe,'emit',proof,task],env=env,capture_output=True,text=True,timeout=120);assert r.returncode==0,r.stderr;raw.write_text(r.stdout)
  replay=w/'replays'/f'{id}.lean';replay.write_text(r.stdout+suffix)
  a=subprocess.run([lean,replay],env=env,capture_output=True,text=True,timeout=180);assert a.returncode==0,(a.stdout,a.stderr)
  audit=w/'standalone-audit'/f'{id}.txt';audit.write_text(a.stdout+a.stderr)
  receipt=w/'evidence'/f'{id}.json'
  subprocess.run(['node',P/'signed-pow-bit-next/receipt.mjs',id,task,proof,raw,replay,vf,audit,receipt],env=env,check=True,capture_output=True,text=True)
  print('verified',id,round(time.monotonic()-t,2),flush=True)
  return id,True,round(time.monotonic()-t,2)
 except Exception as e:
  print('failure',id,str(e)[:600],flush=True)
  return id,False,str(e)
ids=sorted({x['id'] for x in json.loads((w/'proposals.json').read_text()) if not x.get('shared') and not (w/'evidence'/(x['id']+'.json')).exists()})
with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:res=list(pool.map(run,ids))
(w/'verify-summary.json').write_text(json.dumps(res,indent=2)+'\n')
print(sum(x[1] for x in res),'/',len(res),'new pins verified')
