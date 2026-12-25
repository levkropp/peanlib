import json, pathlib, subprocess,os, hashlib, concurrent.futures
P=pathlib.Path.cwd();w=P/'znum-next/auto'
for d in ('raw-replays','replays','verify','standalone-audit','evidence'): (w/d).mkdir(exist_ok=True)
pe=P/'peanis-pinned/.lake/build/bin/peanis';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];env['LEAN_PATH']='';env['LEAN_SRC_PATH']=''
suffix=next((P/'binary-next/auto/replays').glob('*.lean')).read_text().split('\n-- Peanlib\'s external checks')[1]
suffix="\n-- Peanlib's external checks"+suffix
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
def run(id):
 task=w/'tasks'/f'{id}.json';proof=w/'proofs'/f'{id}.json'
 v=subprocess.run([pe,'verify',proof,task],env=env,capture_output=True,text=True);assert v.returncode==0,(id,v.stderr,v.stdout)
 ver=json.loads(v.stdout);assert ver['ok'] and ver['kernel'];(w/'verify'/f'{id}.json').write_text(v.stdout)
 raw=w/'raw-replays'/f'{id}.lean';r=subprocess.run([pe,'emit',proof,task],env=env,capture_output=True,text=True);assert r.returncode==0,(id,r.stderr);raw.write_text(r.stdout)
 replay=w/'replays'/f'{id}.lean';replay.write_text(r.stdout+suffix)
 a=subprocess.run([lean,replay],env=env,capture_output=True,text=True);assert a.returncode==0,(id,a.stdout,a.stderr)
 audit=w/'standalone-audit'/f'{id}.txt';audit.write_text(a.stdout+a.stderr)
 ax=['Replay.'+x for x in ('exportedNegative','exported','verified','paProof','paSound','paConsistent')];assert all("'"+x+"' does not depend on any axioms" in a.stdout for x in ax)
 # Never infer the ordinary export premise from a proof category. The stock
 # reportReplay code checks the emitted negative/ordinary declaration shapes.
 repo=pathlib.Path(os.environ.get('PEANLIB_ROOT', pathlib.Path(__file__).resolve().parents[3]))
 assert (repo/'tools/records.mjs').is_file(), 'Set PEANLIB_ROOT to the Peanlib checkout'
 js="import {readFileSync} from 'node:fs'; import {reportReplay} from './tools/records.mjs'; const [id,...paths]=process.argv.slice(1),x=JSON.parse(readFileSync(0,'utf8')); console.log(JSON.stringify(reportReplay(id,...paths.map(p=>readFileSync(p,'utf8')),x.verification,x.standalone)))"
 checked=subprocess.run(['node','--input-type=module','-e',js,id,*map(str,(task,proof,raw,replay))],cwd=repo,input=json.dumps(dict(verification=ver,standalone=a.stdout)),capture_output=True,text=True)
 assert checked.returncode==0,(id,checked.stderr,checked.stdout)
 rec=json.loads(checked.stdout)
 (w/'evidence'/f'{id}.json').write_text(json.dumps(rec,indent=2)+'\n')
 print('verified',id,flush=True)
ids=sorted({x['id'] for x in json.loads((w/'proposals.json').read_text()) if not (w/'evidence'/(x['id']+'.json')).exists()})
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(run,ids))
