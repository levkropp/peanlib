"""Package only independently verified ENat exact source evidence."""
from pathlib import Path
from shutil import copy2
import json,sys,hashlib
root=Path(__file__).resolve().parent
repo=root.parent.parent
output=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else repo/'.work/enat-release'
output.mkdir(parents=True,exist_ok=False)
target=output/'survey/enat';target.mkdir(parents=True)
ledgers=sorted(root.glob('ledger-enat_*.json'))
entries=[e for path in ledgers for e in json.loads(path.read_text(encoding='utf8'))['entries']]
assert entries and len(entries)==len({e['source'] for e in entries})
def digest(p):return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def cp(p):
    p=Path(p);p=p if p.is_absolute() else repo/p
    relative=p.relative_to(repo)
    assert relative.parts[:2]==('survey','enat'),relative
    dest=output/relative
    if not dest.exists():dest.parent.mkdir(parents=True,exist_ok=True);copy2(p,dest)
for name in ['generate.mjs','exact.py','package.py','ScanTypes.lean','types.ndjson','SentinelBridge.lean','SentinelExtendedBridge.lean','README.md']:
    cp(root/name)
for entry in entries:
    c=entry['paCertificate']; e=c['exact_import']
    receipt=repo/c['evidence_path']; d=receipt.parent
    for file in ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json']:cp(d/file)
    cp(root/'pins'/(d.name+'.json'))
    assert digest(d/'task.json')==c['task_sha256']
    assert digest(d/'proof.json')==c['proof_sha256']
    assert digest(d/'Replay.lean')==c['replay_sha256']
    for path,hash in [('comparison_path','comparison_sha256'),('fresh_import_path','fresh_import_sha256'),('fresh_import_report_path','fresh_import_report_sha256')]:
        if path in e:
            assert digest(repo/e[path])==e[hash],e[path]
            cp(e[path])
    for dep in entry.get('bridgeDependencies',[]):
        assert digest(repo/dep['path'])==dep['sha256'];cp(dep['path'])
fragment={'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':entries}
(target/'entries.json').write_text(json.dumps(fragment,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')
print(output,len(entries),'exact sources',sum(e.get('normalized',False) for e in entries),'normalized',len({e['paCertificate']['evidence_path'] for e in entries}),'distinct PA receipts')

