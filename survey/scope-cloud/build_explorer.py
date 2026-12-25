#!/usr/bin/env python3
"""Generate compact offline scope lanes aligned to the hashed source catalog."""
import argparse,gzip,hashlib,json,collections
from pathlib import Path
p=argparse.ArgumentParser(); p.add_argument('root',type=Path);p.add_argument('audit',type=Path);a=p.parse_args();root=a.root;docs=root/'docs'
manifest=json.loads((root/'sources/mathlib.json').read_text(encoding='utf8')); summary=json.loads((a.audit/'summary.json').read_text(encoding='utf8')); assert summary['mathlib_revision']==manifest['revision'];
lanes=list(summary['all_declarations_by_research_lane']); laneidx={k:i for i,k in enumerate(lanes)}; evidence=['source_path_and_name','source_header_lexical','elaborated_footprint','manual_source_review']; statuses=list(summary['theorems_and_unresolved_by_status'])+['non_theorem_declaration']; statusidx={k:i for i,k in enumerate(statuses)}
rows={}; reviews={}
with gzip.open(a.audit/'slots.ndjson.gz','rt',encoding='utf8') as f:
 for line in f:
  r=json.loads(line);key=(r['path'],r['name'],r['line'],r['kind']);assert key not in rows,key
  rows[key]=[laneidx[r['research_lane']],evidence.index(r['candidate_evidence']),statusidx[r['status']]]
  if r.get('manual_review'):reviews[r['path']+'\0'+r['name']]=r['manual_review']
assert len(rows)==sum(summary['slots'].values()); cmap=docs/'scope-catalog';cmap.mkdir(exist_ok=True); allfiles={}; wrapper='globalThis.PeanlibIndex.add('
for chunk,sha in manifest['chunks'].items():
 b=(docs/'catalog'/f'{chunk}.js').read_bytes();assert hashlib.sha256(b).hexdigest()==sha
 key,files=json.loads('['+b.decode('utf8')[len(wrapper):-2]+']');assert key==chunk
 result=[]
 for path,blob,imports,decls in files:
  aligned=[];counts=collections.Counter();other=collections.Counter()
  for name,line,kind,*_ in decls:
   record=rows.pop((path,name,line,kind));aligned.append(record); (other if kind=='d' else counts)[record[0]]+=1
  allfiles[path]=[sorted(counts.items()),sorted(other.items())];result.append([path,aligned])
 (cmap/f'{chunk}.js').write_text('globalThis.PeanlibScopeCatalog.add('+json.dumps(chunk)+','+json.dumps(result,separators=(',',':'))+');\n',encoding='utf8')
assert not rows,len(rows); data={'revision':summary['mathlib_revision'],'lanes':lanes,'evidence':evidence,'statuses':statuses,'files':allfiles,'reviews':reviews,'footprints_matched':summary['footprints_matched']}
(docs/'scope-map.js').write_text('globalThis.PeanlibScopeMap='+json.dumps(data,ensure_ascii=True,separators=(',',':'))+';\n',encoding='utf8');print(len(allfiles),'files mapped; all source slots aligned')
