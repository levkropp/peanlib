import subprocess,json,pathlib,os,concurrent.futures
P=pathlib.Path.cwd();w=P/'bitvec-next/auto';pe=P/'peanis-pinned/.lake/build/bin/peanis';env=dict(os.environ);env['PATH']=str(P/'toolchains/lean-4.33.1-linux/bin')+':'+env['PATH']
d=w/'check';d.mkdir(exist_ok=True)
def check(id):
 p=w/'proofs'/f'{id}.json';t=w/'tasks'/f'{id}.json'
 a=subprocess.run([pe,'check',p,t],env=env,text=True,capture_output=True)
 (d/f'{id}.json').write_text(a.stdout)
 try:j=json.loads(a.stdout)
 except: j={}
 return id,j.get('ok',False),j.get('issues',[])
ids=sorted({r["id"] for r in json.loads((w/"proposals.json").read_text()) if r["id"].startswith("bvmod")})
with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
 rows=list(pool.map(check,ids))
print(sum(x[1] for x in rows),'/',len(rows),'check ok')
(w/'check-summary.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows:
 if not r[1]: print(r[0],str(r[2])[:250])
