#!/usr/bin/env python3
"""Cross-check every output row and key golden examples."""
import collections,gzip,json,sys
from pathlib import Path
# Test output is independently read, not imported indexer state.
out=Path(sys.argv[1])
summary=json.loads((out/'summary.json').read_text())
records={}
status=collections.Counter(); lane=collections.defaultdict(collections.Counter)
states=collections.Counter(); proof=0; rows=0
with gzip.open(out/'slots.ndjson.gz','rt',encoding='utf8') as file:
    for l in file:
        r=json.loads(l); rows+=1;kind=r['kind'];states[kind]+=1
        lane[r['research_lane']][kind]+=1
        if kind!='d':status[r['status']]+=1
        if r['pa_certificate']=='recorded_replay':
            assert kind=='t' and r['status']=='exact_pa_port_recorded'
            assert r['proof_evidence']['axioms']==[] and r['proof_evidence']['premises']==[]
            proof+=1
        if r.get('manual_review'):
            key=(r['path'],r['name'])
            assert key not in records
            records[key]=r
        # A missing line must not be confused for a confirmed lexical header.
        if not r['source_line_in_range']:assert 'surface_header' not in r
assert dict(states)==summary['slots']
assert dict(status)==summary['theorems_and_unresolved_by_status']
assert {k:dict(v) for k,v in sorted(lane.items())}==summary['all_declarations_by_research_lane']
assert rows==sum(summary['slots'].values())
assert proof==summary['coverage']['verified_ports_ledger']
assert summary['coverage']['exact_PA_provability_denominator'] is None
rh=records['NumberTheory/LSeries/RiemannZeta','RiemannHypothesis']
assert rh['kind']=='d'
assert rh['pa_certificate']=='not_established'
assert rh['formal_equivalence']=='external_host_bridge_locally_verified_axioms_nonempty'
assert set(rh['manual_review']['host_axioms'])=={'propext','Classical.choice','Quot.sound'}
for suffix in ['val','zero','one','two']:
    r=records['Data/Nat/Bits',f'Nat.div2_{suffix}']
    assert r['direct_syntax']=='nat' and r['formal_equivalence'] in {'definitional_bridge_locally_verified','scope_exact_type_import_verified'}
    assert r['manual_review']['host_axioms']==[]
    if r['manual_review'].get('scope_pa_replay'):
        assert r['pa_certificate']=='scope_replay_verified' and r['status'] in {'nat_bridge_PA_replay_verified_exact_import_pending','scope_exact_pa_port_recorded'}
        if r['status']=='scope_exact_pa_port_recorded':
            assert r['manual_review']['scope_pa_replay']['exact_import']['axioms']==[] and r['manual_review']['scope_pa_replay']['exact_import']['fresh_import']
        assert r['manual_review']['scope_pa_replay']['kernel'] and r['manual_review']['scope_pa_replay']['standalone']
    else:
        assert r['pa_certificate']=='not_established' and r['status']=='nat_bridge_locally_verified_PA_certificate_pending'
if ('Data/Int/Basic','Int.natAbs_surjective') in records and records['Data/Int/Basic','Int.natAbs_surjective']['manual_review'].get('scope_pa_replay'):
    z=records['Data/Int/Basic','Int.natAbs_surjective'];assert z['status']=='scope_exact_pa_port_recorded' and z['pa_certificate']=='scope_replay_verified' and z['manual_review']['scope_pa_replay']['exact_import']['axioms']==[]
assert records['Data/Finset/Card','Finset.card_range']['manual_review']['review_status']=='concrete_PA_encoding_candidate'
assert records['Data/Matrix/Mul','Matrix.mul_apply']['manual_review']['review_status']=='finite_specialization_or_schema_review'
assert records['SetTheory/Cardinal/Continuum','Cardinal.aleph0_lt_continuum']['manual_review']['review_status']=='full_generality_not_yet_mapped'
print(f'{rows:,} output rows and {proof:,} exact-port records reconciled; {len(records)} source reviews checked; RH and div2 distinctions passed.')
