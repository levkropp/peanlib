from pathlib import Path
import hashlib,json,re,subprocess,os,time
R=Path(__file__).resolve().parent
P=Path.home()/'peanlib'
env={**os.environ,'LEAN_PATH':str(R)+os.pathsep+str(Path.home()/'peanis/.lake/build/lib/lean'),'LEAN_SRC_PATH':''}
def run(label,args):
 t=time.perf_counter();p=subprocess.run(args,cwd=R,env=env,capture_output=True,timeout=180)
 (R/(label+'.log')).write_bytes(p.stdout+p.stderr)
 assert p.returncode==0,(label,p.stdout[-500:],p.stderr[-500:])
 print(label,round(time.perf_counter()-t,3),p.stdout[:180].decode(errors='replace'),flush=True)
def sha(b):return hashlib.sha256(b).hexdigest()
manifest={}
for tag,n in [('First','product_no_zero_right'),('Second','signed_cancel_offset')]:
 ev=json.loads((P/'evidence'/f'{n}.json').read_text(encoding='utf8'))
 assert ev['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081' and ev['theory']=='pa'
 paths={'task':P/'tasks'/f'{n}.json','proof':P/'proofs'/f'{n}.json','replay':P/'replays'/f'{n}.lean'}
 data={}
 for k,f in paths.items():
  b=f.read_bytes();assert sha(b)==ev['sha256'][k];data[k]=b
  (R/(tag+'-'+k+f.suffix)).write_bytes(b)
 manifest[tag]={'id':n,'evidence_sha256':sha((P/'evidence'/f'{n}.json').read_bytes()),'receipt_sha256':{k:sha(v) for k,v in data.items()}}
 source=data['replay'].decode()
 a=re.search(r'def target : Peanis.Form :=\s*(peanis_table% "[^"]+")',source)
 b=re.search(r'(?:noncomputable )?def certificate : Peanis.Proof :=\s*(peanis_table% "[^"]+")',source)
 assert a and b
 (R/(tag+'OriginalData.lean')).write_text('import Peanis.Sharing\nnamespace '+tag+'OriginalData\nset_option maxRecDepth 65536\ndef target : Peanis.Form :=\n  '+a[1]+'\ndef certificate : Peanis.Proof :=\n  '+b[1]+'\nend '+tag+'OriginalData\n',encoding='utf8')
 run(tag+'AuthorityGen',['lean','-M','2048','--run','GeneratePlan.lean','authority',str(paths['task']),tag+'Task.lean',tag+'Task'])
 run(tag+'PlanGen',['lean','-M','2048','--run','GeneratePlan.lean','plan',str(paths['proof']),tag+'Plan.lean',tag+'Plan'])
 for suffix in ['Task','OriginalData','Plan']:
  run(tag+suffix+'Compile',['lean','-M','2048','-o',tag+suffix+'.olean',tag+suffix+'.lean'])
 proof='import '+tag+'Task\nimport '+tag+'OriginalData\nimport '+tag+'Plan\nopen Peanis CompactPA\nnamespace '+tag+'Proof\nset_option maxRecDepth 65536\nset_option maxHeartbeats 32000000\ntheorem exactTarget : '+tag+'Task.formula = '+tag+'OriginalData.target := rfl\ntheorem exactCertificate : verified '+tag+'Task.formula '+tag+'Plan.rows '+tag+'Plan.root = some '+tag+'OriginalData.certificate := rfl\ntheorem actualAccept : accept .pa '+tag+'Task.formula '+tag+'OriginalData.certificate = true := verify_sound exactCertificate\ntheorem derives : Derives .pa [] '+tag+'Task.formula := verify_derives exactCertificate\n#print axioms exactTarget\n#print axioms exactCertificate\n#print axioms actualAccept\n#print axioms derives\nend '+tag+'Proof\n'
 (R/(tag+'Proof.lean')).write_text(proof,encoding='utf8')
 run(tag+'ProofCompile',['lean','-M','2048','-o',tag+'Proof.olean',tag+'Proof.lean'])
 manifest[tag]['plan_sha256']=sha((R/(tag+'Plan.lean')).read_bytes())
 manifest[tag]['plan_bytes']=(R/(tag+'Plan.lean')).stat().st_size
 (R/'ReceiptManifest.json').write_text(json.dumps(manifest,indent=2),encoding='utf8')
