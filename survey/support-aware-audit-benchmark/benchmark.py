import hashlib,json,pathlib,subprocess,time
p=pathlib.Path('.work'); names=['Dioph.div_dioph','Int.cast_npow']
args=['node','tools/audit-source-certificates.mjs','--mode','pa-replay','--jobs','2']
for name in names:args+=['--name',name]
ledger=hashlib.sha256(pathlib.Path('sources/scope-evidence.json').read_bytes()).hexdigest()
def run(label,include):
 t=time.monotonic();raw=subprocess.check_output(args+(['--include-supports'] if include else []));sec=time.monotonic()-t
 j=json.loads(raw); assert j['ok'] and j['counts']['selectedSources']==2 and j['counts']['uniquePAProofs']==2 and j['counts']['newPassedPAReplays']==2
 assert all(r['check']['newKernelCheck'] and r['check']['newStandaloneCheck'] for r in j['receipts'])
 path=p/('next137-bench-'+label+'.json');path.write_bytes(raw)
 return {'label':label,'seconds':round(sec,3),'actualUniqueReplays':2,'reportSHA256':hashlib.sha256(raw).hexdigest(),'receiptKeys':sorted(r['key'] for r in j['receipts']),'scopeLedgerSHA256':j['scopeLedgerSHA256']}
old1=run('old-first',False);old2=run('old-second',False);new=run('new-support-aware',True)
assert old1['receiptKeys']==old2['receiptKeys']==new['receiptKeys']
assert old1['scopeLedgerSHA256']==old2['scopeLedgerSHA256']==new['scopeLedgerSHA256']
assert hashlib.sha256(pathlib.Path('sources/scope-evidence.json').read_bytes()).hexdigest()==ledger
summary={'selection':names,'oldTwoPasses':{'seconds':round(old1['seconds']+old2['seconds'],3),'actualUniqueReplaysPerPass':2,'totalActualRootReplays':4},'newOnePass':{'seconds':new['seconds'],'totalActualRootReplays':2},'speedup':round((old1['seconds']+old2['seconds'])/new['seconds'],3),'runs':[old1,old2,new],'notes':'Same exact two root lineages and two PA checks each in independent old source-audit passes; support-inclusive single pass validates all primary and support links and runs both roots once. Not a compiler/kernel change.'}
(p/'next137-audit-benchmark.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
