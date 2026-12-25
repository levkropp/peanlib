"""Independent extraction of closure model from exact stock NDJSON. Not a Rust parser proof."""
import json,sys,hashlib
from pathlib import Path
src=Path(sys.argv[1]); dest=Path(sys.argv[2])
raw=src.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='1a842a8295e119978c875a4fc8b43ba05c8a4dcade895b54aec054b351773a33'
names={0:()};expr={};blocks=[];target=None;seen=set()
for line in raw.decode('utf8').splitlines():
 r=json.loads(line)
 if 'in' in r:
  k=next(k for k in r if k!='in');q=r[k];names[r['in']]=names[q['pre']]+((k,q.get('str',q.get('i'))),)
  if names[r['in']]==(('str','Examples'),('str','zero_add')):target=r['in']
 elif 'ie' in r:
  k=next(k for k in r if k!='ie');q=r[k];ds=set()
  if k=='const':ds.add(q['name'])
  elif k=='proj':ds.add(q['typeName']);ds|=expr[q['struct']]
  elif k=='app':ds|=expr[q['fn']]|expr[q['arg']]
  elif k in ('lam','forallE'):ds|=expr[q['type']]|expr[q['body']]
  elif k=='letE':ds|=expr[q['type']]|expr[q['value']]|expr[q['body']]
  elif k=='mdata':assert q['data']=={};ds|=expr[q['expr']]
  elif k not in ('sort','bvar','natVal'):raise ValueError(k)
  expr[r['ie']]=ds
 elif 'meta' not in r and 'il' not in r:
  k=next(iter(r));q=r[k];entries=[q] if k!='inductive' else [x for g in ('types','ctors','recs') for x in q[g]]
  assert k in ('thm','def','inductive')
  ns=[v['name'] for v in entries]; group=set(ns);deps=set();related=set()
  assert len(ns)==len(group)
  for v in entries:
   assert v.get('isUnsafe',False)==False
   assert v.get('safety','safe')=='safe'
   for x in ('type','value'):
    if x in v:deps|=expr[v[x]]
   for rr in v.get('rules',[]):deps|=expr[rr['rhs']];related.add(rr['ctor'])
   related|=set(v.get('all',[]))|set(v.get('ctors',[]))|({v['induct']} if 'induct' in v else set())
  ext=(deps|related)-group; internal=deps&group
  assert ext<=seen
  assert not internal or k=='inductive'
  seen|=group
  blocks.append((ns,sorted(ext),sorted(internal),k))
assert target and len(seen)==338 and len(blocks)==252
code='import Global\nnamespace FixedBaseline\n\ndef fixedTarget : Nat := '+str(target)+'\n'
code+='def fixedBlocks : List Block := [\n'
for i,(ns,ext,internal,k) in enumerate(blocks):
 kind={'thm':'thm','def':'defn','inductive':'inductive'}[k]
 code+=f'  {{names := {ns}, external := {ext}, internal := {internal}, kind := .{kind}, allowed := true, key := {i}}}'+(',' if i+1<len(blocks) else '')+'\n'
code+=']\n'
code+='def fixedClasses : List Class := ['+', '.join('.newConst' if target in ns else '.matched' for ns,*_ in blocks)+']\n'
code+='''set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fixed_plan_check :
    run (entries fixedBlocks) fixedTarget [] [] fixedBlocks = some fixedClasses := by
  decide
theorem fixed_plan : ValidPlan (entries fixedBlocks) fixedTarget [] [] fixedBlocks fixedClasses := run_sound fixed_plan_check
theorem fixed_unique : (allNames fixedBlocks).Nodup := by simpa using plan_global_unique fixed_plan (by simp)
#print axioms fixed_plan_check
#print axioms fixed_plan
#print axioms fixed_unique
end FixedBaseline
'''
dest.write_text(code,'utf8')
print('fixed closure extracted independently',len(blocks),'blocks,',len(seen),'names, target raw ID',target)

