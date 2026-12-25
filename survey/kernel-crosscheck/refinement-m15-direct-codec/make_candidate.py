import pathlib,subprocess,os,hashlib
p=pathlib.Path(os.environ["TEMP"])/"peanis-target-only-m13"
q=pathlib.Path.cwd()
with (q/"candidate.stream").open("wb") as o:
 r=subprocess.run([str(p/"m13_target_projector.exe"),str(p/"untrusted-certificate.txt")],stdout=o,stderr=subprocess.PIPE)
 if r.returncode: raise RuntimeError(r.stderr.decode())
 print(r.stderr.decode())
print("combined exact stream",hashlib.sha256((q/"candidate.stream").read_bytes()).hexdigest())