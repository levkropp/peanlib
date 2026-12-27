"""Rename complete checked standalone modules to prevent declaration collisions with the separate additive receipt. No proof bytes or formula changes other than explicit namespace renaming."""
from pathlib import Path
import hashlib,json,re
base=Path(__file__).resolve().parent;s=base/'mul-core-receipt';d=base/'support';r=json.loads((s/'evidence.json').read_text());assert r['receiptSchema']=='peanis/checked-pa/v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((s/'Replay.lean').read_bytes())==r['sha256']['replay']
renames={'Peanis':'QuadMulKernel','PeanisMeta':'QuadMulMeta','Replay':'MulReplay','Arithmetic':'MulArithmetic'}
rows=[]
for name,new in [('Replay','MulReplay'),('Arithmetic','MulArithmetic')]:
 inp=s/(name+'.lean'); out=d/(new+'.lean');old=inp.read_bytes();text=old.decode('utf8');text=re.sub(r'\b(Peanis|PeanisMeta|Replay|Arithmetic)\b',lambda m:renames[m.group(0)],text);out.write_text(text);rows.append({'canonical':str(inp.relative_to(base)),'canonicalSHA256':sha(old),'isolated':str(out.relative_to(base)),'isolatedSHA256':sha(out.read_bytes())})
(base/'mul-isolation.json').write_text(json.dumps({'taskSHA256':r['sha256']['task'],'proofSHA256':r['sha256']['proof'],'replaySHA256':r['sha256']['replay'],'renames':renames,'files':rows},indent=2)+'\n')
