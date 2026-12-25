from pathlib import Path
import os,hashlib
src=Path(os.environ["TEMP"])/"peanis-m12-binding-fixture"/"projection.txt"
lines=src.read_text().splitlines();n=int(lines[0].split()[1]);assert len(lines)==n+3 and lines[-2]=="T 331" and lines[-1]=="P 21358"
rows=lines[1:-2];t=331;p=21358
def write(name,rows,t,p):
 data=("\n".join([f"M12-CONSTRUCTOR-1 {len(rows)}",*rows,f"T {t}",f"P {p}"])+"\n").encode()
 Path(name).write_bytes(data);print(name,len(data),hashlib.sha256(data).hexdigest())
# New, independent data-only proof term p via app p (intro hyp) old_p.
# Nothing in this enlarged constructor DAG has been compiled as a stock Lean declaration.
r=list(rows)
def add(s):
 i=len(r);r.append(s);return i
hyp=add("C 19");intro=add("C 21");ident=add(f"A {intro} {hyp}")
ap=add("C 22");ap1=add(f"A {ap} {t}");ap2=add(f"A {ap1} {ident}");new=add(f"A {ap2} {p}")
write("new-valid.stream",r,t,new)
# Same exact authorized target but fresh false proof data.
r=list(rows[:332]);hole=len(r);r.append("C 18");write("new-hole.stream",r,t,hole)
# Entirely valid different theorem zero=zero with fresh reflexivity proof.
r=["C 1","C 6","A 1 0","A 2 0","C 11","A 4 0","C 20","A 6 5"]
write("wrong-target-valid-proof.stream",r,3,7)
# Malformed forward reference and wrong cert typed root.
r=list(rows[:332]);r.append("A 332 0");write("malformed-forward.stream",r,t,332)
write("wrong-proof-type.stream",list(rows[:332]),t,t)