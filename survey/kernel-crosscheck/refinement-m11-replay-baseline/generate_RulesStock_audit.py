import json,hashlib,sys
from pathlib import Path
src=Path(sys.argv[1]);dst=Path(sys.argv[2])
raw=src.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='46541b08dab283d49579bda2d43d9656fbb6aad186e6ec95a995b3eac145a39f'
names={0:'Name.anonymous'};decls=[]
for line in raw.decode('utf8').splitlines():
 r=json.loads(line)
 if 'in' in r:
  k=next(k for k in r if k!='in');q=r[k]
  names[r['in']]=f'(Name.str {names[q["pre"]]} {json.dumps(q["str"],ensure_ascii=False)})' if k=='str' else f'(Name.num {names[q["pre"]]} {q["i"]})'
 elif not any(x in r for x in ('meta','il','ie')):
  k=next(iter(r));q=r[k];entries=[q] if k!='inductive' else [x for g in ('types','ctors','recs') for x in q[g]]
  decls.extend(names[x['name']] for x in entries)
assert len(decls)==84
code='import RulesStock\nimport Lean\nopen Lean Elab Command\n\ndef baselineNames : List Name := [\n  '+',\n  '.join(decls)+']\n\n'
code+='''run_cmd do
  let mut seen : Std.HashSet Name := {}
  for n in baselineNames do
    if seen.contains n then throwError m!"duplicate baseline name {n}"
    seen := seen.insert n
    unless (← getEnv).contains n do throwError m!"missing stock declaration {n}"
    let axs ← Lean.collectAxioms n
    unless axs.isEmpty do throwError m!"baseline declaration {n} has axioms {axs}"
    let ci ← getConstInfo n
    match ci with
    | .axiomInfo _ | .quotInfo _ | .opaqueInfo _ => throwError m!"forbidden baseline kind {n}"
    | _ => pure ()
  logInfo m!"STOCK_RULESSTOCK_ALL_ZERO_AXIOMS {seen.size}/{baselineNames.length}"
set_option pp.all true in
#check @StockRules.boolFalse
#print axioms StockRules.boolFalse
'''
dst.write_text(code,'utf8')

