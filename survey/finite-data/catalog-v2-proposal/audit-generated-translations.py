from pathlib import Path
import json,collections,functools,re
import argparse
p=argparse.ArgumentParser();p.add_argument('mathlib',type=Path);p.add_argument('scan',type=Path);p.add_argument('output',type=Path);args=p.parse_args();base=args.mathlib;scan=args.scan
thms=set()
for line in scan.open(encoding='utf8'):
 mod,rs=json.loads(line);thms.update(r[0] for r in rs if r[1]=='t')
a=[]
for line in scan.open(encoding='utf8'):
 module,rows=json.loads(line)
 ip=base/'.lake/build/lib/lean'/Path(*module.split('.')).with_suffix('.ilean')
 if not ip.is_file():continue
 obj=json.loads(ip.read_text(encoding='utf8'))
 missing={r[0] for r in rows if r[1]=='t'}-set(obj['decls'])
 for key,ref in obj['references'].items():
  if not isinstance(ref,dict) or not ref.get('definition'):continue
  k=json.loads(key).get('c',{})
  if k.get('m')==module and k.get('n') in missing:a.append([module,k['n'],ref['definition']])
counts=collections.Counter();valid=collections.Counter();result=[]
@functools.lru_cache(maxsize=128)
def source(m):return (base/Path(*m.split('.')).with_suffix('.lean')).read_text(encoding='utf8').splitlines()
for mod,n,loc in a:
 if len(loc)!=5:continue
 i,c,j,e,origin=loc
 if i!=j:continue
 line=source(mod)[i];token=line[c:e].strip();counts[token]+=1
 if token in ['to_additive','to_dual','to_multiplicative','to_additive_reorder','to_dual_existing'] and origin in thms and origin!=n:
  valid[token]+=1
  result.append({'module':mod,'source':n,'source_line':i+1,'reference_definition':loc,'source_token':token,'generated_from':origin,'private':n.startswith('_private.')})
print('top generated source tokens',counts.most_common(18));print('valid exact attributes',valid,'total',len(result),'distinct',len({r['source']for r in result}))
args.output.write_text(json.dumps({'token_counts':counts,'verified_translation_attr_origin_candidates':result},ensure_ascii=False,indent=2),encoding='utf8')
