#!/usr/bin/env python3
"""Candidate combined CLI regression; use stock Lean 4.33.1 on PATH.
Run from checkout root after lake build. Optional receipt directories can
supply larger proof.json/task.json fixtures; no existing files are rewritten."""
import hashlib,json,os,pathlib,subprocess,sys,tempfile
root=pathlib.Path(__file__).resolve().parents[1]
binary=root/".lake"/"build"/"bin"/("peanis.exe" if os.name=="nt" else "peanis")
env={**os.environ,"LEAN_PATH":"","LEAN_SRC_PATH":""}
sha=lambda b:hashlib.sha256(b).hexdigest()
audit="".join("'Replay."+n+"' does not depend on any axioms\n" for n in ("verified","paProof","paSound","paConsistent","exportedNegative","exported")).encode()
def run(args,rc=0):
 p=subprocess.run([str(binary),*map(str,args)],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 assert p.returncode==rc and not p.stderr,(args,p.returncode,p.stdout[:150],p.stderr[:300])
 return p.stdout
def check_report(report,engine):
 assert report["ok"] and report["kernel"] and report["taskPinned"] and report["engine"]==engine
 if engine=="certificate-stock":
  assert report["receiptSchema"]=="peanis/checked-pa/v1" and report["emitCommand"]=="emit-checked"
  assert report["verificationSource"]=="linked-stock-v1" and report["verifiedBool"]
  assert report["normalizedGoal"]==report["checked"]["goal"]
  assert report["stdout"].replace("\r\n","\n").encode()==audit and not report["stderr"]
 else:
  assert report["receiptSchema"]=="peanis/legacy/v0" and report["emitCommand"]=="emit"
def compare(proof,task,engine,out,label):
 before={p:sha(p.read_bytes()) for p in (proof,task)}
 base=json.loads(run(["verify-checked",proof,task]))
 both=json.loads(run(["verify-emit-checked",proof,task]));src=both.pop("emittedSource").encode()
 assert both==base,(label,"report changed")
 check_report(both,engine)
 assert src==run([both["emitCommand"],proof,task]).replace(b"\r\n",b"\n"),(label,"source changed")
 file=out/"Replay.lean";file.write_bytes(src)
 p=subprocess.run(["lean","Replay.lean"],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 assert p.returncode==0 and not p.stderr and file.read_bytes()==src and p.stdout.replace(b"\r\n",b"\n")==both["stdout"].replace("\r\n","\n").encode(),(label,p.returncode,p.stdout[:200],p.stderr[:200])
 assert before=={p:sha(p.read_bytes()) for p in (proof,task)}
 print(label,"exact report + standalone bytes + stock replay",sha(src),flush=True)
def bad(args,rc,error=None):
 report=json.loads(run(args,rc));assert not report["ok"] and "emittedSource" not in report
 if error is not None:assert report["error"]==error,report
 print("fail closed",args[0],error or "invalid proof",flush=True)
with tempfile.TemporaryDirectory() as tmp:
 out=pathlib.Path(tmp)
 def fixture(name,raw):
  p=out/name;p.write_text(json.dumps(raw,separators=(",",":")),encoding="utf-8");return p
 def task(proof,name):
  data=json.loads(proof.read_text(encoding="utf-8-sig"));data[2]="?";return fixture(name,data)
 small=root/"Examples"/"induction.json";small_task=task(small,"small-task.json")
 lib=root/"Examples"/"library.json";lib_task=task(lib,"library-task.json")
 aca=fixture("aca.json",["aca0",["=",0,0],"rfl"]);aca_task=task(aca,"aca-task.json")
 est=root/"Examples"/"rational_error.json";est_task=task(est,"estimate-task.json")
 wrong_mode=fixture("wrong-mode.json",["aca0",json.loads(small_task.read_text())[1],"?"])
 malformed=out/"malformed.json";malformed.write_text('["pa",',encoding="utf-8")
 bad(["verify-emit-checked",small],1,"task_required")
 bad(["verify-emit-checked",small,lib_task],1,"task_mismatch")
 bad(["verify-emit-checked",small,wrong_mode],1,"task_mismatch")
 bad(["verify-emit-checked",small_task,small_task],1)
 bad(["verify-emit-checked",malformed,small_task],1)
 bad(["verify-emit-checked",small,malformed],2)
 compare(small,small_task,"certificate-stock",out,"induction")
 compare(lib,lib_task,"certificate-stock",out,"library")
 compare(aca,aca_task,"legacy-stock-fallback",out,"unsupported ACA fallback")
 compare(est,est_task,"legacy-stock-fallback",out,"unsupported estimate fallback")
 for arg in sys.argv[1:]:
  d=pathlib.Path(arg).resolve();compare(d/"proof.json",d/"task.json","certificate-stock",out,d.name)
print("combined regression passed")
