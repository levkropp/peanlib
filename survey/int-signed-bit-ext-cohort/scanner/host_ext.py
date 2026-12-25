import json,pathlib,subprocess,os,time,collections
P=pathlib.Path.cwd();w=P/'signed-bit-ext-next';host=w/'host';build=P/'signed-bit-next/.build';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];ml=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=P/'mathlib-pinned',env=env,text=True).strip();env['LEAN_PATH']=ml+':'+str(P/'peanis-pinned/.lake/build/lib/lean')+':'+str(build)
rows=json.loads((w/'auto/proposals.json').read_text());groups=collections.defaultdict(list)
for r in rows:groups[r['id']].append(r)
for id,rs in groups.items():
 suf=id.split('_')[-1];f=host/f'SignedBitExtPort_{suf}.lean';replay=('ParityReplay_' if id.startswith('parity') else 'ExtReplay_')+suf
 checks='\nopen Lean Meta Elab Command in\nrun_cmd liftTermElabM do\n'
 for r in rs:checks+=f'  let s ← getConstInfo ``{r["source"]}\n  let t ← getConstInfo ``Peanlib.SignedBits.{r["alias"]}\n  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {r["source"]}"\n  let ax ← collectAxioms ``Peanlib.SignedBits.{r["alias"]}\n  unless ax.isEmpty do throwError "Axioms in {r["source"]}: {{ax}}"\n  logInfo "exact zero-axiom: {r["source"]}"\n'
 f.write_text(f'import IntBitExtSupport\nimport Mathlib.Data.Int.Lemmas\nimport {replay}\nimport ParityReplay_b08834f2b77d044a\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.SignedBits\n'+'\n\n'.join(r['theorem'] for r in rs)+'\nend Peanlib.SignedBits\n'+checks)
 t=time.monotonic();x=subprocess.run([lean,'-o',build/(f.stem+'.olean'),f],env=env,capture_output=True,text=True);f.with_suffix('.audit.txt').write_text(x.stdout+x.stderr);print('host',id,len(rs),x.returncode,round(time.monotonic()-t,2),flush=True);print(x.stdout+x.stderr)
