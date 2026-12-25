from pathlib import Path
root=Path(__file__).parent
n=len(list(root.glob("DBatch*.lean")))
s=(root/"LocalCases.lean").read_text(encoding="utf-8")
body=s[s.index("theorem exact00"):s.index("#print axioms")]
prefix="".join(f"import DBatch{i:02d}\n" for i in range(n))+"open Lean4Lean CompactDependent ActualDerives\nnamespace LocalCases\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n"
allproofs="".join(body.replace("00",f"{i:02d}")+f"#print axioms exact{i:02d}\n" for i in range(n))
tail=(root/"AggregateTail.lean.txt").read_text(encoding="utf-8")
(root/"AllDerivesBatches.lean").write_text(prefix+allproofs+tail,encoding="utf-8")