from pathlib import Path
import re,json,hashlib,sys
p=Path(sys.argv[1]);repo=Path(sys.argv[2]);n="product_no_zero_right"
def get(rel):return (repo/rel).read_bytes()
ev=json.loads(get(f"evidence/{n}.json"))
hashes={}
for kind,rel in [("task",f"tasks/{n}.json"),("proof",f"proofs/{n}.json"),("replay",f"replays/{n}.lean")]:
 b=get(rel);h=hashlib.sha256(b).hexdigest();hashes[kind]=h
 assert h==ev["sha256"][kind],(kind,h,ev["sha256"][kind])
 (p/(kind+Path(rel).suffix)).write_bytes(b)
assert ev["id"]==n and ev["theory"]=="pa" and ev["peanis"]=="eeb77c79c5cb80abfa709301af9cc02f0c346081"
s=get(f"replays/{n}.lean").decode()
a=re.search(r'def target : Peanis.Form :=\s*(peanis_table% "[^"]+")',s)
b=re.search(r'(?:noncomputable )?def certificate : Peanis.Proof :=\s*(peanis_table% "[^"]+")',s)
assert a and b
(p/"ReceiptData.lean").write_text("import Replay\nnamespace ReceiptData\ndef target : Peanis.Form :=\n  "+a[1]+"\ndef certificate : Peanis.Proof :=\n  "+b[1]+"\nend ReceiptData\n",encoding="utf-8")
(p/"ReceiptEvidence.json").write_text(json.dumps(ev,indent=2),encoding="utf-8")
(p/"ReceiptBinding.json").write_text(json.dumps({"id":n,"peanis":ev["peanis"],"lean":ev["lean"],"files":hashes,"sourceTargetTable":a[1],"sourceCertificateTable":b[1]},indent=2),encoding="utf-8")
print(hashes)
