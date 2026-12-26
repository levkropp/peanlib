from pathlib import Path
import json,re,hashlib
b=Path('.work/lucas-order-strict153');out=b/'composed';out.mkdir(exist_ok=True);old=Path('.work/lucas-lehmer-pa151');read=lambda p:p.read_text(encoding='utf8');sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
anchor=read(b/'terminal/Replay.lean');assert sha(anchor.split('namespace Replay',1)[0])=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15';(out/'Replay.lean').write_text(anchor,encoding='utf8');p=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence/LegacyBlockSupport.lean');(out/p.name).write_text(read(p),encoding='utf8')
def link(folder,module):
 raw=read(folder/'Replay.lean');pre,body=raw.split('namespace Replay',1);h=sha(pre);assert h in ['327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'];(out/(module+'.lean')).write_text('import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
for k,module in [('half','LLStrictHalfLinked'),('order','LLStrictOrderLinked'),('order-project','LLStrictOrderProjectionLinked')]:link(old/k,module)
if (b/'strict-cardinality/Replay.lean').exists():link(b/'strict-cardinality','LLStrictCardLinked')
for name,module in [('lucas-lehmer-zmod','LLStrictNativeResidueLinked'),('lucas-minfac','LLStrictNativeMinLinked')]:link(Path(f'survey/finite-data/{name}/receipt'),module)
p=Path('survey/finite-data/lucas-minfac/receipt/GroupedPort.lean');(out/'LLStrictNativeMinHost.lean').write_text(re.sub(r'\bReplay\b','LLStrictNativeMinLinked',read(p)),encoding='utf8')
print('strict order and exact native minfac recurrence sources linked')
