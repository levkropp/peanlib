import subprocess,hashlib
from pathlib import Path
repo=Path(r'C:\Users\Med\peanlib');rev='3e42e704effda80611072ea97b8646cf4b9e4dd2'
out=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-stock-replay-core-m11');out.mkdir(exist_ok=True)
paths=['replays/array_entry_back.lean','replays/array_product_nonzero.lean','survey/fin-graphs/evidence/graphs_f250e36e331e360c/Replay.lean']
prefixes=[]
for p in paths:
 raw=subprocess.check_output(['git','show',f'{rev}:{p}'],cwd=repo)
 data=raw.replace(b'\r\n',b'\n')
 prefix=data[:data.index(b'namespace Replay\n')]
 assert b'namespace Replay\n' not in prefix and prefix.rstrip().endswith(b'end Peanis.ReplayBlock')
 assert hashlib.sha256(prefix).hexdigest()=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
 print(rev,p,'source sha256',hashlib.sha256(raw).hexdigest(),'stable prefix sha256',hashlib.sha256(prefix).hexdigest())
 prefixes.append(prefix)
m7=Path(r'C:\Users\Med\AppData\Local\Temp\slean-peanis-refinement-m7\replay-export\Replay.lean').read_bytes().replace(b'\r\n',b'\n')
assert all(p==prefixes[0] for p in prefixes)
assert m7[:m7.index(b'namespace Replay\n')]==prefixes[0]
(out/'Replay.lean').write_bytes(prefixes[0])
print('Exact committed reusable prelude',len(prefixes[0]),'bytes; no candidate-specific namespace')

