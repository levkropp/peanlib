from pathlib import Path
import re,shutil
repo=Path('../peanlib-public'); d=Path('.work/signed-flt-base/evidence/scope_flt_bundle'); idx={}; duplicates={}
for p in (repo/'survey').rglob('*.lean'):
 if p.stem in idx and p.read_bytes()!=idx[p.stem].read_bytes():duplicates.setdefault(p.stem,[idx[p.stem]]).append(p)
 else:idx[p.stem]=p
order=[];seen=set()
def rec(name):
 if name in seen or '.' in name or name in ('Lean','Std','Init','Replay','GraphHost'):return
 seen.add(name)
 if name not in idx:print('MISSING',name);return
 p=idx[name]
 if name in duplicates:print('DUPLICATE',name, str(p),len(duplicates[name]))
 for imp in re.findall(r'^import\s+(\S+)',p.read_text(encoding='utf-8-sig'),re.M):rec(imp)
 order.append(name);shutil.copy2(p,d/(name+'.lean'));print('COPY',name,p)
rec('ZModPowerCoprimeSupport')
(d/'dependency-order.txt').write_text('\n'.join(order)+'\n')
