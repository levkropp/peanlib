from pathlib import Path
import re
base=Path('.work/lucas-lehmer-pa151');out=base/'composed';out.mkdir(exist_ok=True)
old=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence')
(out/'Replay.lean').write_bytes((base/'final'/'Replay.lean').read_bytes())
for f in ['LegacyBlockSupport.lean','LegacyBlockPinned.lean.txt']:(out/f).write_bytes((old/f).read_bytes())
for k,module in {'order':'LLOrderLinked','order-project':'LLOrderProjectionLinked','cardinality':'LLCardinalityLinked'}.items():
 raw=(base/k/'Replay.lean').read_text(encoding='utf8');p,body=raw.split('namespace Replay',1)
 import hashlib
 h=hashlib.sha256(p.encode()).hexdigest()
 imports='import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n'
 (out/(module+'.lean')).write_text(imports+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
 print(module,h)
