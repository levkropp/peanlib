from pathlib import Path
import json,hashlib,re,shutil
b=Path('.work/lucas-lehmer-necessity152');out=b/'composed';out.mkdir(exist_ok=True)
old=Path('.work/lucas-lehmer-pa151');stock=Path('.work/tranche72/qr-full/stock')
read=lambda p:p.read_text(encoding='utf8');sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
qr=Path('survey/quadratic-reciprocity-landmark/evidence');two=Path('survey/quadratic-reciprocity-two-exact/evidence');core=Path('survey/checked-quadratic-criterion-cohort/evidence');qridx=json.loads(read(qr/'component-index.json'));twoidx=json.loads(read(two/'component-index.json'))
prior=[Path(r['linked_path']) for r in qridx.values()]+[Path(twoidx['terminal']['linked_path']),core/'QuadraticFormalLinks.lean',qr/'QRFormalLinks.lean',two/'QRTwoFormalLinks.lean']
for p in prior:
 public=read(p);q=stock/p.name;assert sha(public)==sha(read(q)),p
 (out/p.name).write_text(public,encoding='utf8');o=stock/(p.stem+'.olean');assert o.exists(),o;shutil.copyfile(o,out/o.name)
helper=Path('survey/checked-odd-prime-power-cyclic-cohort/evidence/LegacyBlockSupport.lean');assert sha(read(helper))==sha(read(stock/helper.name));shutil.copyfile(stock/(helper.stem+'.olean'),out/(helper.stem+'.olean'));(out/helper.name).write_text(read(helper),encoding='utf8')
components={'general-pair':('LLNecGeneralLinked',b/'general-pair'),'power-relations':('LLNecPowerRelationsLinked',b/'power-relations'),'mersenne-shapes':('LLNecShapesLinked',b/'mersenne-shapes'),'euler-two-three':('LLNecEulerLinked',b/'euler-two-three'),'binomial-pair':('LLNecBinomialLinked',b/'binomial-pair'),'trace-bridge':('LLNecTraceBridgeLinked',b/'trace-bridge'),'oldpower':('LLNecOldPowerLinked',old/'power'),'oldlucas':('LLNecOldLucasLinked',old/'lucas-link')}
for k,(module,p) in components.items():
 raw=read(p/'Replay.lean');pre,body=raw.split('namespace Replay',1);h=sha(pre);assert h in ['327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'],(k,h)
 imports='import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n';(out/(module+'.lean')).write_text(imports+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
for name in ['LLNativePriorLinked.lean','LLNativeGroupedPort.lean','LLSuffHost.lean']:(out/name).write_text(read(old/'composed'/name),encoding='utf8')
print('Exact public QR source bytes + same stock compiled anchor audited, new linked components generated')
