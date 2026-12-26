from pathlib import Path
import sys,os,subprocess,time,hashlib,json,re,statistics,shutil
p,old,w,lean,exporter,*rest=map(Path,sys.argv[1:])
rounds=int(str(rest[0])) if rest else 3
base=os.environ.copy()
base["LEAN_SYSROOT"]=str(lean.parent.parent)
base["PATH"]=str(lean.parent)+os.pathsep+base.get("PATH","")
base["LEAN_SRC_PATH"]=""
generic=base["LEAN_PATH"].split(os.pathsep)
cases={
 "First":dict(module="GenuineReceipt",src=old/"GenuineReceipt.lean",expected=old/"Genuine.ndjson",trace=old/"Genuine.trace",worker=w/"target/release/examples/m35_receipt_worker.exe",stockpaths=[old]),
 "Second":dict(module="SecondReceipt",src=p/"SecondReceipt.lean",expected=p/"Second.ndjson",trace=p/"Second.trace",worker=w/"target/release/examples/m37_receipt_worker.exe",stockpaths=[p,old])}
replay=Path(os.environ["TEMP"])/"peanis-stock-replay-core-m11"
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(label,argv,d,env,binary=None):
    t=time.perf_counter()
    log=d/(label+".log")
    with log.open("wb") as err:
        if binary:
            with binary.open("wb") as out:res=subprocess.run([str(a)for a in argv],cwd=d,env=env,stdout=out,stderr=err)
        else:res=subprocess.run([str(a)for a in argv],cwd=d,env=env,stdout=err,stderr=subprocess.STDOUT)
    elapsed=time.perf_counter()-t
    if res.returncode!=0:raise RuntimeError((label,res.returncode,log.read_text(encoding="utf-8",errors="replace")[-1800:]))
    return round(elapsed*1000,3)
def internal(log,pat,keys):
    m=re.search(pat,log.read_text(encoding="utf-8",errors="replace"),re.S)
    if not m:raise ValueError((log,pat))
    return {k:float(v) for k,v in zip(keys,m.groups())}
results=[]
out=p/"Bench"
out.mkdir(exist_ok=True)
for n in range(1,rounds+1):
    for family,c in cases.items():
        d=out/f"{family}-{n}"
        d.mkdir(exist_ok=True)
        stock=dict(base,LEAN_PATH=os.pathsep.join(map(str,[d,*c["stockpaths"],replay])))
        gated=dict(base,LEAN_PATH=os.pathsep.join([str(d),*generic]))
        data={}
        stocksrc=d/(c["module"]+".lean"); shutil.copyfile(c["src"],stocksrc)
        versrc=d/(family+"Verified.lean"); shutil.copyfile(p/(family+"Verified.lean"),versrc)
        data["stock_direct_ms"]=run("stock_direct",[lean,"-M","2048","-o",d/(c["module"]+".olean"),stocksrc],d,stock)
        data.update(internal(d/"stock_direct.log",r"shared nodes (\d+), emit (\d+)ms, stock addDecl (\d+)ms",["producer_nodes","producer_emit_ms","stock_kernel_ms"]))
        candidate=d/"Candidate.ndjson"
        data["stock_export_ms"]=run("stock_export",[exporter,c["module"],"--",c["module"]+".directProof"],d,stock,binary=candidate)
        assert sha(candidate)==sha(c["expected"]),(family,"candidate hash changed",sha(candidate))
        traced=d/"Native.trace"
        native=dict(base,M23_TRACE=str(traced),SLEAN_RESEARCH_IOTA_TRACE="1")
        data["instrumented_native_wall_ms"]=run("instrumented_native",[c["worker"],candidate],d,native)
        data.update(internal(d/"instrumented_native.log",r"setup_ms=([0-9.]+) check_ms=([0-9.]+)",["native_setup_ms","native_check_ms"]))
        assert sha(traced)==sha(c["trace"]),(family,"native trace hash changed",sha(traced),sha(c["trace"]))
        datafile=d/(family+"TraceData.lean")
        data["adapter_ms"]=run("adapter",[sys.executable,p/"adapt_generic.py",candidate,traced,datafile,family],d,gated)
        assert sha(datafile)==sha(p/(family+"TraceData.lean")),(family,"normalized proof data changed")
        data["witness_data_compile_ms"]=run("witness_data_compile",[lean,"-M","2048","-o",d/(family+"TraceData.olean"),datafile],d,gated)
        data["independent_witness_wall_ms"]=run("independent_witness",[lean,"-M","2048","-o",d/(family+"Verified.olean"),versrc],d,gated)
        data.update(internal(d/"independent_witness.log",r"readback (\d+)ms; all-frame stock proof validation (\d+)ms; declaration binding (\d+)ms; total (\d+)ms",["witness_readback_ms","witness_validation_ms","witness_binding_ms","witness_internal_total_ms"]))
        log=(d/"independent_witness.log").read_text(encoding="utf-8",errors="replace")
        assert f"'{family}Verified.replayed' does not depend on any axioms" in log
        assert f"'{family}Verified.exactTarget' does not depend on any axioms" in log
        assert "original candidate theorem still absent" in log
        run("manifest_audit",[sys.executable,p/"verify_manifest.py",traced,d/"FrameWitnesses.json"],d,gated)
        data["full_current_pipeline_ms"]=round(sum(data[k] for k in ["stock_direct_ms","stock_export_ms","instrumented_native_wall_ms","adapter_ms","witness_data_compile_ms","independent_witness_wall_ms"]),3)
        record=dict(family=family,round=n,candidateSha256=sha(candidate),traceSha256=sha(traced),manifestSha256=sha(d/"FrameWitnesses.json"),**data)
        results.append(record)
        (out/"RawResults.json").write_text(json.dumps(results,indent=2),encoding="utf-8")
        print(json.dumps(record),flush=True)
summary={family:{k:round(statistics.median(x[k]for x in results if x["family"]==family),3)for k in results[0] if k.endswith("_ms") or k=="producer_nodes"} for family in cases}
(out/"Medians.json").write_text(json.dumps(summary,indent=2),encoding="utf-8")
print(json.dumps(summary,indent=2),flush=True)
