from pathlib import Path
import re,hashlib,json,sys
p=Path(sys.argv[1])
c=(p/'Replay.lean').read_bytes().decode()
m={'Peanis':'ZsqrtdAddPA.Peanis','PeanisMeta':'ZsqrtdAddPA.PeanisMeta','peanis_table':'zsqrtd_add_pa_table','Replay':'ZsqrtdAddReplay'}
n=re.sub(r'\b(?:'+ '|'.join(sorted(m,key=len,reverse=True))+r')\b',lambda t:m[t[0]],c)
(p/'ZsqrtdAddReplay.lean').write_bytes(n.encode())
(p/'namespace-isolation.json').write_bytes((json.dumps(dict(substitution=m,canonical='Replay.lean',canonical_sha256=hashlib.sha256(c.encode()).hexdigest(),isolated='ZsqrtdAddReplay.lean',isolated_sha256=hashlib.sha256(n.encode()).hexdigest()),indent=2)+'\n').encode())
