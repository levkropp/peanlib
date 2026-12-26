from pathlib import Path
import json,re,collections,functools
import argparse
p=argparse.ArgumentParser();p.add_argument('mathlib',type=Path);p.add_argument('peanlib',type=Path);p.add_argument('output',type=Path);args=p.parse_args();base=args.mathlib;m=args.peanlib
cats={}
for p in (m/'docs/catalog').glob('*.js'):
 t=p.read_text(encoding='utf8'); prefix='globalThis.PeanlibIndex.add('; slug,files=json.loads('['+t[len(prefix):-2]+']')
 for file,blob,imports,decls in files:cats['Mathlib.'+file.replace('/','.') ]={r[0]for r in decls if r[2]=='t'}
counts=collections.Counter();examples=collections.defaultdict(list)
for mod,indexed in cats.items():
 if not indexed:continue
 p=base/'.lake/build/lib/lean'/Path(*mod.split('.')).with_suffix('.ilean')
 ip=json.loads(p.read_text(encoding='utf8'));src=(base/Path(*mod.split('.')).with_suffix('.lean')).read_text(encoding='utf8').splitlines()
 for key,ref in ip['references'].items():
  if not isinstance(ref,dict) or not ref.get('definition'):continue
  k=json.loads(key).get('c',{}); n=k.get('n');loc=ref['definition']
  if k.get('m')!=mod or n not in indexed or loc[0]>=len(src):continue
  row=src[loc[0]];i,c,j,e=loc[:4]
  token=row[c:e].strip() if i==j else ''
  category='other'
  if len(loc)==5:
   category='generated_origin'
   if re.search(r'\bto_(?:additive|dual|multiplicative)\b',row):category='generated_translation'
  elif token and (n==token or n.endswith('.'+token)):
   pre=row[:c]
   if re.search(r'\b(?:theorem|lemma)\s+$',pre):category='handwritten'
   elif re.match(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|nonrec|scoped|local)\s+)*(alias|export)\b',pre):category='alias_export'
  counts[category]+=1
  if len(examples[category])<10:examples[category].append([mod,n,loc,row.strip()[:150]])
print(json.dumps(counts,indent=2))
args.output.write_text(json.dumps({'counts':counts,'examples':examples},ensure_ascii=False,indent=2),encoding='utf8')
