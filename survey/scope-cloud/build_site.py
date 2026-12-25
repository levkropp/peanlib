#!/usr/bin/env python3
"""Build the offline research-scope page's evidence data from a reconciled audit."""
import argparse,csv,json
from pathlib import Path
p=argparse.ArgumentParser(); p.add_argument('audit',type=Path); p.add_argument('destination',type=Path); a=p.parse_args()
summary=json.loads((a.audit/'summary.json').read_text(encoding='utf8'))
with (a.audit/'review-targets.csv').open(encoding='utf-8-sig',newline='') as f: targets=list(csv.DictReader(f))
with (a.audit/'review-packets.csv').open(encoding='utf-8-sig',newline='') as f:
    packets=[[int(r['priority']),r['source_path'],r['lane'],int(r['theorem_slots']),int(r['pinned_targets_open']),int(r['verified_local_bridges_open'])] for r in csv.DictReader(f)]
reviews=json.loads((a.audit/'reviews.json').read_text(encoding='utf8'))['records']
assert summary['all_theorem_slots']==sum(summary['theorems_and_unresolved_by_status'].values())
assert sum(summary['slots'].values())==sum(sum(v.values()) for v in summary['all_declarations_by_research_lane'].values())
data={'summary':summary,'targets':targets,'packets':packets,'reviews':reviews}
a.destination.write_text('globalThis.PeanlibScope='+json.dumps(data,ensure_ascii=True,separators=(',',':'))+';\n',encoding='utf8')
