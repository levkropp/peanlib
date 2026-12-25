import hashlib,json,os,pathlib,shutil,subprocess,time
root=pathlib.Path.cwd()
old=root.parent/"peanis";new=root/".work"/"peanis-v002-checked-candidate3";math=root.parent/"landau-windows"/"lean"
orig=root/"survey"/"nat-rootlane-bits"/"evidence"/"struct_ea79627a2fa88d0f"
out=root/".work"/"linked-provenance-pilot";out.mkdir(exist_ok=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def readnorm(p): return p.read_text(encoding="utf-8").replace("\r\n","\n")
def run(cmd,cwd,env=None,log=None):
 t=time.monotonic()
 p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
 ms=round((time.monotonic()-t)*1000)
 if log:
  log.write_bytes(p.stdout);log.with_suffix(log.suffix+".stderr").write_bytes(p.stderr)
 if p.returncode:raise RuntimeError((str(cmd),p.stdout[-2500:],p.stderr[-2500:]))
 return p.stdout,ms
oldpin=run(["git","rev-parse","HEAD"],old)[0].decode().strip()
newpin=run(["git","rev-parse","HEAD"],new)[0].decode().strip()
assert oldpin=="eeb77c79c5cb80abfa709301af9cc02f0c346081" and newpin=="c72f0ed14a6c4ff08610a32eabc36c181b481889"
before={p.name:sha(p) for p in orig.iterdir() if p.is_file()}
mathpath=run(["lake","env","powershell","-NoProfile","-Command","$env:LEAN_PATH"],math)[0].decode().strip()
stock=os.environ.copy();stock["LEAN_PATH"]="";stock["LEAN_SRC_PATH"]=""
oldReceipt=json.loads(readnorm(orig/"evidence.json"))
proof=orig/"proof.json";task=orig/"task.json"
assert sha(proof)==oldReceipt["sha256"]["proof"] and sha(task)==oldReceipt["sha256"]["task"]
expected=["verified","paProof","paSound","paConsistent","exportedNegative","exported"]
rows=[]
for variant,project,verify,emit in [("legacy",old,"verify","emit"),("checked",new,"verify-checked","emit-checked")]:
 d=out/variant;d.mkdir(exist_ok=True)
 bin=project/".lake"/"build"/"bin"/"peanis.exe";cmd=[bin]
 for p in orig.iterdir():
  if p.is_file() and (p.suffix==".lean" or p.name in {"task.json","proof.json","evidence.json"}):
   shutil.copyfile(p,d/p.name)
 total=time.monotonic()
 pre,checkms=run(cmd+["check",proof,task],project,log=d/"check.json")
 verification,verifyms=run(cmd+[verify,proof,task],project,log=d/"verify.json")
 j=json.loads(verification);assert j["ok"] and j["kernel"] and json.loads(pre)==j["checked"],j
 raw,emitms=run(cmd+[emit,proof,task],project,log=d/"emit.lean")
 if variant=="legacy":
  src=raw.decode().replace("\r\n","\n")+"\n"+readnorm(root/"tools"/"PA.lean.inc")
  assert src==readnorm(orig/"Replay.lean"),"historical replay changed"
 else:
  assert j["engine"]=="certificate-stock" and j["receiptSchema"]=="peanis/checked-pa/v1" and j["verifiedBool"] and j["taskPinned"] and j["emitCommand"]=="emit-checked" and j["verificationSource"]=="linked-stock-v1"
  src=raw.decode().replace("\r\n","\n")
 (d/"Replay.lean").write_text(src,encoding="utf-8")
 env=stock.copy();env["LEAN_PATH"]=str(d)
 lean=["lean","+leanprover/lean4:v4.33.1","-M","4096","-T","10000000","--root=."]
 replay,replayms=run(lean+["-o","Replay.olean","Replay.lean"],d,env,log=d/"standalone.log")
 if variant=="legacy":assert replay.decode().replace("\r\n","\n")==oldReceipt["standalone"]
 else:assert replay.decode().splitlines()==[f"'Replay.{n}' does not depend on any axioms" for n in expected]
 verifytotal=round((time.monotonic()-total)*1000)
 bridge,bridgems=run(lean+["-o","GraphBridge.olean","GraphBridge.lean"],d,env,log=d/"bridge.log")
 env["LEAN_PATH"]=str(d)+os.pathsep+mathpath
 freshMs=0
 for name,srcmod,checkmod,record in [
   ("Nat.bit_mod_two","ExtraExactRaw_e35a09e7","ExtraCheckRaw_e35a09e7","ExtraExactImport_e35a09e7.log"),
   ("Nat.bodd_bit","ExtraExactNormalized_4fa20da1","ExtraCheckNormalized_4fa20da1","ExtraExactImport_4fa20da1.log")]:
  _,a=run(lean+["-o",srcmod+".olean",srcmod+".lean"],d,env,log=d/(srcmod+".log"))
  fresh,b=run(lean+[checkmod+".lean"],d,env,log=d/(checkmod+".log"))
  assert fresh.decode().replace("\r\n","\n")==readnorm(orig/record),name
  freshMs+=a+b;print(variant,name,"raw original fresh audit identical",flush=True)
 rows.append(dict(route=variant,check_ms=checkms,verify_ms=verifyms,emit_ms=emitms,standalone_ms=replayms,verify_emit_standalone_total_ms=verifytotal,bridge_ms=bridgems,source_fresh_comparisons_ms=freshMs,full_ms=round((time.monotonic()-total)*1000)))
 print(rows[-1],flush=True)
after={p.name:sha(p) for p in orig.iterdir() if p.is_file()}
assert before==after
(out/"timing.json").write_text(json.dumps({"oldpin":oldpin,"checkedLocalPin":newpin,"exactSources":["Nat.bit_mod_two","Nat.bodd_bit"],"rows":rows,"historicalFilesUnchanged":before==after},indent=2),encoding="utf-8")
print("legacy and checked stock proof pipelines both pass direct + normalized source import; historical files unchanged",flush=True)

