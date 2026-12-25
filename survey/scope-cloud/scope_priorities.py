#!/usr/bin/env python3
"""Rank review work packets and audited targets, never treating a source tag as a proof."""
import collections,csv,gzip,json,sys
from pathlib import Path
out=Path(sys.argv[1]); filecounts=collections.defaultdict(collections.Counter); tasks=[]
with gzip.open(out/'slots.ndjson.gz','rt',encoding='utf8') as f:
    for line in f:
        r=json.loads(line)
        if r['kind']=='t':
            filecounts[r['path']][r['status']]+=1
            filecounts[r['path']]['lane:'+r['research_lane']]+=1
        elif r['kind']=='?':
            filecounts[r['path']]['unresolved_source_slot']+=1
        status=r['status']
        t=r.get('manual_review')
        if status=='recognized_target_proof_pending':
            tasks.append((5,r['path'],r['line'],r['name'],'recognized pinned target (hard number theory; long-horizon)',str(r.get('target_ops')),r['target_sha256']))
        elif status=='scope_exact_pa_port_recorded':
            tasks.append((8,r['path'],r['line'],r['name'],'Supplementary exact PA port checked; canonical inventory integration separate',t['obligation'],t['scope_pa_replay']['exact_import']['comparison_path']))
        elif status=='nat_bridge_PA_replay_verified_exact_import_pending':
            tasks.append((1,r['path'],r['line'],r['name'],'PA certificate and standalone replay checked; axiom-free exact import pending',t['obligation'],t['scope_pa_replay']['evidence_path']))
        elif status=='nat_bridge_locally_verified_PA_certificate_pending':
            tasks.append((1,r['path'],r['line'],r['name'],'exact local bridge checked; pin/link division proof & replay',t['obligation'],t.get('evidence_path','')))
        elif t and t['review_status']=='concrete_PA_encoding_candidate':
            priority=2 if r['direct_syntax']=='nat' else 3
            tasks.append((priority,r['path'],r['line'],r['name'],'audited arithmetic encoding proposal (not proven)',t['encoding']+' / '+t['obligation'],''))
        elif t:
            tasks.append((6,r['path'],r['line'],r['name'],'review only; not a full PA port target',t['encoding']+' / '+t['obligation'],''))
with (out/'review-targets.csv').open('w',encoding='utf-8-sig',newline='') as f:
    w=csv.writer(f);w.writerow(['priority','source_path','line','name','status','next_obligation','existing_evidence'])
    w.writerows(sorted(tasks))
route_rank={
    'nat_grammar_extension':1,'natural_number_hidden_structure_review':2,
    'signed_rational_encoding_review':3,'finite_data_encoding_review':4,
    'formal_syntax_computability_review':5,
    'real_complex_analysis_or_topology_review':6,
    'abstract_algebra_or_order_review':7,
    'higher_order_generic_review':8,
    'higher_structure_review':9,'set_cardinal_foundations_review':10,
    'unassessed_review':11
}
packets=[]
for p,c in filecounts.items():
    open_direct=c['recognized_target_proof_pending']; bridge=c['nat_bridge_locally_verified_PA_certificate_pending']+c['nat_bridge_PA_replay_verified_exact_import_pending']
    for lane in route_rank:
        count=c['lane:'+lane]
        if count and lane!='nat_grammar_extension':
            packets.append((route_rank[lane]+2,-count,p,lane,count,open_direct,bridge,'source triage ONLY; review all statements before accepting candidates'))
    nat=c['nat_surface_grammar_gap']+bridge
    if open_direct or bridge or nat:
        packets.append((0 if bridge else 2 if nat else 6,-(open_direct+nat),p,'direct_grammar_and_bridge_work',open_direct+nat,open_direct,bridge,'pinned or Nat-syntax queue; not all items yet translated'))
with (out/'review-packets.csv').open('w',encoding='utf-8-sig',newline='') as f:
    w=csv.writer(f);w.writerow(['priority','source_path','lane','theorem_slots','pinned_targets_open','verified_local_bridges_open','interpretation'])
    for rank,_,p,lane,count,d,b,note in sorted(packets):
        w.writerow([rank,p,lane,count,d,b,note])
print(f'{len(tasks)} explicitly reviewed/proposed tasks; {len(packets)} source-file review packets; rows are candidates for triage, not PA proof obligations until pinned.')
