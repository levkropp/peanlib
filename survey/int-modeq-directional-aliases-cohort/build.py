import pathlib,re,subprocess,os,sys
root=pathlib.Path(sys.argv[1]); mp=sys.argv[2]; env=dict(os.environ,LEAN_PATH=str(root)+os.pathsep+mp,LEAN_SRC_PATH=''); files={p.stem:p for p in root.glob('*.lean')};done=set();active=set()
def go(name):
 if name in done:return
 if name in active:raise RuntimeError(name)
 active.add(name);p=files[name]
 for m in re.findall(r'^import\s+([\w.]+)',p.read_text(encoding='utf-8'),re.M):
  if m in files:go(m)
 if not p.with_suffix('.olean').exists():
  e=env if name not in ('Replay',) else dict(env,LEAN_PATH=''); out=subprocess.run(['lean','--root=.','-o',name+'.olean',p.name],cwd=root,env=e,capture_output=True); p.with_suffix('.audit.txt').write_bytes(out.stdout+out.stderr); print(name,out.returncode,flush=True)
  if out.returncode: print((out.stdout+out.stderr).decode('utf8',errors='replace'));sys.exit(1)
 done.add(name);active.remove(name)
go(sys.argv[3]);print('ORDER',list(done))