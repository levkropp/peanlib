from pathlib import Path
from shutil import copy2
import json,sys,hashlib
root=Path(__file__).resolve().parent
repo=root.parent.parent
output=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else repo/'.work/enat-quantifier-release'
output.mkdir(parents=True,exist_ok=False)
target=output/'survey/enat-quantifiers';target.mkdir(parents=True)
entries=[e for path in sorted(root.glob('ledger-*.json')) for e in json.loads(path.read_text(encoding='utf8'))['entries']]
assert entries and len(entries)==len({e['source'] for e in entries})
def digest(p):return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def cp(p):
    p=Path(p);p=p if p.is_absolute() else repo/p
    relative=p.relative_to(repo)
    assert relative.parts[:2]==('survey','enat-quantifiers'),relative
    dest=output/relative
    if not dest.exists():dest.parent.mkdir(parents=True,exist_ok=True);copy2(p,dest)
for name in ['generate.mjs','exact.py','package.py','QuantifierBridge.lean','README.md']:cp(root/name)
for entry in entries:
    c=entry['paCertificate'];e=c['exact_import'];receipt=repo/c['evidence_path'];d=receipt.parent
    for file in ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json']:cp(d/file)
    cp(root/'pins'/(d.name+'.json'))
    for key,default in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:
        assert digest(d/default)==c[key+'_sha256']
    for path,hash in [('comparison_path','comparison_sha256'),('fresh_import_path','fresh_import_sha256')]:
        assert digest(repo/e[path])==e[hash],e[path];cp(e[path])
    for dep in entry.get('bridgeDependencies',[]):
        p=repo/dep['path'];assert digest(p)==dep['sha256']
        if p.relative_to(repo).parts[:2]==('survey','enat-quantifiers'):cp(p)
fragment={'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':entries}
(target/'entries.json').write_text(json.dumps(fragment,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')
print(output,len(entries),'exact full-domain quantified sources')

