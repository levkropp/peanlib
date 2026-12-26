from pathlib import Path
import re,hashlib
b=Path('.work/lucas-order-semantic156');out=b/'composed';out.mkdir(exist_ok=True);read=lambda p:p.read_text(encoding='utf8');sha=lambda s:hashlib.sha256(s.encode()).hexdigest();old=Path('.work/lucas-lehmer-pa151');omega=Path('.work/lucas-omega-powers154');strict=Path('.work/lucas-order-strict153/composed')
a=read(b/'terminal/Replay.lean');assert sha(a.split('namespace Replay',1)[0])=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15';(out/'Replay.lean').write_text(a,encoding='utf8');p=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence/LegacyBlockSupport.lean');(out/p.name).write_text(read(p),encoding='utf8')
def link(folder,module):
 raw=read(folder/'Replay.lean');pre,body=raw.split('namespace Replay',1);h=sha(pre);assert h in ['327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'];(out/(module+'.lean')).write_text('import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
for k,module in [('half','LLOrderHalfLinked'),('order','LLOrderLeastLinked'),('order-project','LLOrderProjectionLinked')]:link(old/k,module)
link(b/'native-unique','LLOrderUniqueAux');link(omega/'native-graph','LLOmegaNativeGraphLinked')
for name in ['LLStrictNativeResidueLinked.lean','LLStrictNativeMinLinked.lean','LLStrictNativeMinHost.lean','LLStrictOrderHost.lean']:(out/name).write_text(read(strict/name),encoding='utf8')
(out/'NativeGraphHost.lean').write_text(read(omega/'composed/NativeGraphHost.lean'),encoding='utf8')
print('semantic minimal order exact PA links and native interpretation source prepared')
