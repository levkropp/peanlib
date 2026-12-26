from pathlib import Path
import re,hashlib,shutil
base=Path('.work/lucas-lehmer-pa151');out=base/'composed'
old=Path('survey/finite-data/lucas-lehmer-zmod/receipt')
raw=(old/'Replay.lean').read_text(encoding='utf8');prefix,body=raw.split('namespace Replay',1)
assert hashlib.sha256(prefix.encode()).hexdigest()=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
(out/'LLNativePriorLinked.lean').write_text('import Replay\nimport LegacyBlockSupport\n\n'+re.sub(r'\bReplay\b','LLNativePriorLinked','namespace Replay'+body),encoding='utf8')
g=(old/'GroupedPort.lean').read_text(encoding='utf8')
(out/'LLNativeGroupedPort.lean').write_text(re.sub(r'\bReplay\b','LLNativePriorLinked',g),encoding='utf8')
rootHost=Path('survey/checked-lucas-lehmer-sufficiency-cohort/generator/LLSuffHostOriginal.lean').read_text(encoding='utf8')
host=re.sub(r'\bReplay\b','LLNativePriorLinked',rootHost.replace('import GroupedPort','import LLNativeGroupedPort'))
(out/'LLSuffHost.lean').write_text(host,encoding='utf8')
print('native canonical old replay body and previous GroupedPort renamed; root conditional bridge reused')

