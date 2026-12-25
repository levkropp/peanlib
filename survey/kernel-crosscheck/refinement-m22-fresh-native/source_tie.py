from pathlib import Path
import sys,subprocess,hashlib,json
root=Path(sys.argv[1]);packet=Path.cwd()
assert subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()=="a4a914958b8daf0f66f02625f6a7455b61d6ac00"
pins={
"AuthorizedTarget.ndjson":"8ae4ada7927e0aef8dd997195689d60a3481bd79f1639e7fd35bf61f13ae515f",
"AuthorizedAuthority.ndjson":"95cd3b78098e1af4d9654a30a84246260dcd6f179bfd91f4553a411d3eb5a1bf",
"FreshCandidate.ndjson":"20efa7dcabce8b59d28542114e8c54bd0874aa414cf2741b14c2d2dcc861def3",
"variant-double/FreshCandidate.ndjson":"2687bd2b635bd6e610ab34ba43e709d197eb7e52f3c1d2eeb3c5b4f042074d71",
}
for p,h in pins.items():assert hashlib.sha256((packet/p).read_bytes()).hexdigest()==h,p
auth=root/"engines/slean-olean/src/ndjson/direct_target_authority.ndjson"
assert auth.read_bytes()==(packet/"AuthorizedAuthority.ndjson").read_bytes()
src=(root/"engines/slean-olean/src/ndjson/baseline_research.rs").read_text("utf-8-sig")
for a in ["DIRECT_TARGET_AUTH","local.e(prop)?","local.e(v.cval.ty)?","if candidate_ty!=authority_ty","partition_bound(canonical,&self.fixed,bound)","if *fixed!=exact","if !matched.contains(&n)"]:
 assert a in src,a
worker=(root/"engines/slean-kernel/examples/m22_fresh_worker.rs").read_text("utf-8-sig")
assert "const EXPECTED" not in worker and "include_bytes!" not in worker
for a in ["session.partition_direct_target_only(candidate)?","worker.check(&plan.export().decls,k)","verified_policy::registration_choice(result.is_ok()","registered.add(target_record.clone(),1)"]:
 assert a in worker,a
# Actual system clock chronology corroborates separately ordered source logs.
assert (packet/"FreshActualCheck.log").stat().st_mtime < (packet/"WireProofStock.log").stat().st_mtime
assert (packet/"variant-double/VariantActualCheck.log").stat().st_mtime < (packet/"variant-double/VariantStockCheck.log").stat().st_mtime
for n in ("FreshActualCheck.log","variant-double/VariantActualCheck.log"):
 assert "TARGET-ONLY actual accepted" in (packet/n).read_text("utf-8-sig")
for n in ("WireProofStock.log","variant-double/VariantStockCheck.log"):
 s=(packet/n).read_text("utf-8-sig");assert s.count("does not depend on any axioms")==7 and "sorryAx" not in s
print("Exact immutable target authority/independent source worker gates, two raw untrusted candidate hashes and native-first chronology verified.")

