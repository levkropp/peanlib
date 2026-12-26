from pathlib import Path
import sys
w,p=map(Path,sys.argv[1:3]);ex=w/"engines/slean-kernel/examples"
s=(ex/"m33_probe_worker.rs").read_text(encoding="utf-8")
s=s.replace("m33_probe.ndjson","m35_genuine.ndjson").replace('"M33Probe"','"GenuineReceipt"').replace('"natOrdinary"','"directProof"')
s=s.replace("this.stock.len()!=7","this.stock.len()!=155").replace("registered.len(),8","registered.len(),156").replace("8 entries","156 entries")
(ex/"m35_receipt_worker.rs").write_text(s,encoding="utf-8")
(ex/"m35_genuine.ndjson").write_bytes((p/"Genuine.ndjson").read_bytes())
