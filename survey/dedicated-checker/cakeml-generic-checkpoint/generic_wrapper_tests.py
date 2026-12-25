from pathlib import Path
import hashlib,json,subprocess,time
root=Path(__file__).parent
raw=(root/'../m14-slean-bench/source/candidate.stream').read_bytes()
rows=raw.decode().splitlines(); nodes=rows[1:-2]
def authority(r,idx): return ('M12-TARGET-1 '+str(len(r))+'\n'+'\n'.join(r)+f'\nT {idx}\n').encode()
auth=authority(nodes[:168],167)
small=b'M12-CONSTRUCTOR-1 9\nC 1\nC 6\nA 1 0\nA 2 0\nC 11\nA 4 0\nC 20\nA 6 5\nC 18\nT 3\nP 7\n'
auth2=authority(small.decode().splitlines()[1:5],3)
variantnodes=nodes[:]
def add(n): variantnodes.append(n);return len(variantnodes)-1
hyp=add('C 19'); intro=add('C 21'); ident=add(f'A {intro} {hyp}'); app=add('C 22'); f=add(f'A {app} 167'); f=add(f'A {f} {ident}'); p=add(f'A {f} 9955')
variant=('M12-CONSTRUCTOR-1 '+str(len(variantnodes))+'\n'+'\n'.join(variantnodes)+f'\nT 167\nP {p}\n').encode()
header=b'ACCEPT-PA-AUTH-1\n'; footer=b'END-PA-ACCEPT-1\n'; refuse=b'REJECT-PA-1\n'
exe=root/'cake-x64/generic-wrapper.cake'
cases=[
('independent authorized carry / original proof',auth,raw,True),
('independent authorized carry / distinct proof',auth,variant,True),
('second independent authorization / same executable',auth2,small,True),
('wrong proof target (valid different theorem)',auth,small,False),
('wrong authority (valid different theorem)',auth2,raw,False),
('bad root within authority',auth.replace(b'T 167\n',b'T 0\n'),raw,False),
('authority forbidden proof tag',auth.replace(b'C 1\n',b'C 19\n',1),raw,False),
('authority nonprior ref',auth.replace(b'A 1 0\n',b'A 168 0\n',1),raw,False),
('authority leading zero',auth.replace(b'M12-TARGET-1 168',b'M12-TARGET-1 0168'),raw,False),
('authority trailing junk',auth+b'\n',raw,False),
('authority missing newline',auth[:-1],raw,False),
('certificate bad root',auth,raw.replace(b'P 9955\n',b'P 0\n'),False),
('certificate trailing junk',auth,raw+b'\n',False),
('certificate missing newline',auth,raw[:-1],False)]
sha=lambda b:hashlib.sha256(b).hexdigest()
report=[]
for label,a,p,accept in cases:
    expected=header+a+p+footer if accept else refuse
    then=time.monotonic()
    r=subprocess.run([exe],input=a+p,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    assert r.returncode==0 and r.stdout==expected,(label,r.returncode,r.stdout[:200],r.stderr)
    # Additional host gate independent of executable, pinning bytes.
    assert (r.returncode==0 and r.stdout==header+a+p+footer)==accept
    report.append(dict(case=label,authoritySha256=sha(a),proofSha256=sha(p),outputSha256=sha(r.stdout),accept=accept,wallMs=(time.monotonic()-then)*1000))
(root/'generic-authority.stream').write_bytes(auth)
(root/'generic-small-authority.stream').write_bytes(auth2)
(root/'generic-wrapper-tests.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
