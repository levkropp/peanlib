#!/usr/bin/env python3
"""Evidence-aware overlay for the immutable Peanlib/Mathlib catalog.
Only exact replay/comparison receipts count as verified. Source tags are
research leads, not mathematical proofs or exclusions from PA.
"""
import argparse, collections, gzip, hashlib, json, re, subprocess
from pathlib import Path

WRAPPER = 'globalThis.PeanlibIndex.add('
DECL = re.compile(r'\b(?:theorem|lemma|def|abbrev|opaque|axiom|instance|class|structure|inductive|example)\s+')
# Header/name markers are deliberately conservative. A lexical hit is not
# a type inference, and can omit section variables or notation expansions.
MARKERS = {
    "nat": r'ℕ|\bNat\b',
    "integer": r'ℤ|\bInt\b',
    "rational": r'ℚ|\bRat\b',
    "real": r'ℝ[≥₀∞]*|\bReal\b',
    "complex": r'ℂ|\bComplex\b',
    "finite": r'\b(?:Fin|Finset|Fintype|Finite|List|Multiset|Array|Vector|BitVec|Finsupp|ZMod|Matrix)\b',
    "functions": r'→|↪|↠|≃|\b(?:Function|Injective|Surjective|Bijective|Embedding|Equiv)\b',
    "infinite_sum_or_limit": r'∑\\x27|∏\\x27|∫|∞|\b(?:Tendsto|Filter|HasSum|HasProd|tsum|tprod|lim|Integral)\b',
    "generic_type": r'\b(?:Type|Sort|α|β|γ|δ)\b',
    "set": r'\b(?:Set|SetLike|Setoid|PSet|ZFSet)\b',
    "universe_cardinal": r'ℵ|𝔠|\b(?:Cardinal|Ordinal)\b',
    "choice": r'\b(?:Classical|Choice|AxiomOfChoice|choice|Zorn)\b',
    "typeclass": r'\[\s*(?:[A-Za-z_]\w*\s+)?(?:Group|Monoid|Ring|Field|Semiring|Module|Fintype|Finite|TopologicalSpace|MeasurableSpace|CompleteSpace|Category|NormedSpace|Decidable|Nonempty|Inhabited)\b',
    "higher_structures": r'\b(?:Category|Functor|NatTrans|NaturalTransformation|Scheme|Sheaf|Manifold|TopologicalSpace|Measure|Ultrafilter)\b'
}
MARKERS = {k: re.compile(v) for k, v in MARKERS.items()}
# Priority lanes are a routing convenience. Keep all lexical tags separately.
FINITE_DATA={'Fin','Finset','Fintype','List','Multiset','Array','Vector','BitVec','Finsupp','DFinsupp','Matrix','ZMod','Bool','Option','Prod','Sum','PNat','PFin','ULift','W','WSeq','Part','Equiv','ListRotate'}
SIGNED_DATA={'Int','Rat','ZNum','Num','PosNum','NNRat','Dyadic'}
FORMAL_DATA={'Lean','Tactic','Util','Testing','Computability','ModelTheory','Control'}
def read_json(p): return json.loads(p.read_text(encoding='utf8'))
def sha(b): return hashlib.sha256(b).hexdigest()
def compact(x): return json.dumps(x,ensure_ascii=False,separators=(',',':'))
def blob_hash(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def strip_header(text,start):
    """Conservative surface slice from catalog's exact source line.
    Stop at first top-level declaration assignment. Skip strings/comments
    and nested binder defaults. A missing delimiter yields no lexical tags."""
    # Try same line before looking at previous declaration prefix. Avoid
    # grabbing another declaration in nearby lines.
    lines=text
    offset=start-1
    if offset<0 or offset>=len(lines): return None
    line=lines[offset]
    m=DECL.search(line)
    if not m:
        # Attribute/source name may be immediately after declaration keyword.
        prev=offset-1
        if prev<0 or not DECL.search(lines[prev]): return None
        offset=prev
        m=DECL.search(lines[prev])
    sample='\n'.join(lines[offset:min(offset+45,len(lines))])
    i=m.start()
    depth=0; block=0; quote=False
    while i<len(sample):
        two=sample[i:i+2]; c=sample[i]
        if block:
            if two=='/-': block+=1;i+=2;continue
            if two=='-/': block-=1;i+=2;continue
            i+=1;continue
        if quote:
            if c=='\\': i+=2;continue
            if c=='"':quote=False
            i+=1;continue
        if two=='/-':block=1;i+=2;continue
        if two=='--':
            j=sample.find('\n',i);i=len(sample) if j==-1 else j+1;continue
        if c=='"':quote=True;i+=1;continue
        if c in '([{⟨':depth+=1
        if c in ')]}⟩':depth=max(depth-1,0)
        if depth==0 and (two==':=' or (sample[i:i+6]=='where ' and (i==0 or sample[i-1].isspace()))):
            return re.sub(r'\s+',' ',sample[m.start():i]).strip()
        # Another likely declaration began: current slice not reliable.
        if c=='\n' and i>m.end():
            tail=sample[i+1:sample.find('\n',i+1) if '\n' in sample[i+1:] else len(sample)]
            if re.match(r'^(?:@\[[^\n]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|axiom|structure|class|inductive)\b',tail):
                return None
        i+=1
    return None

def surface_tags(header):
    return sorted([tag for tag,p in MARKERS.items() if p.search(header or '')])

def route(path,name,cls,tags,fp):
    # Applied only to research queue; it does NOT assert expressibility.
    p=path.split('/'); ns=name.split('.')[0]
    domains=[]; const=[]
    if fp:
        domains=fp[0][0]; const=fp[0][1]
        if fp[1]:
            domains=domains+fp[1][0];const=const+fp[1][1]
    roots={str(x).split('.')[0] for x in domains+const}
    if cls=='arithmetic': return 'translated_arithmetic'
    if cls=='nat': return 'nat_grammar_extension'
    if cls=='unresolved': return 'unresolved_source_name'
    # First pass typed footprint may override broad module categorization,
    # but closure/genericity still requires an explicit review.
    if roots & {'Cardinal','Ordinal','ZFSet','PSet'} or 'universe_cardinal' in tags or p[0]=='SetTheory':
        return 'set_cardinal_foundations_review'
    if roots & {'CategoryTheory'} or p[0] in {'CategoryTheory','AlgebraicGeometry','AlgebraicTopology','Condensed'}:
        return 'higher_structure_review'
    if roots & {'Real','Complex','ENNReal','NNReal'} or {'real','complex'} & set(tags) or p[:2] in (['Data','Real'],['Data','Complex'],['NumberTheory','LSeries'],['NumberTheory','ModularForms']) or p[0] in {'Analysis','MeasureTheory','Probability','Topology','Dynamics'}:
        return 'real_complex_analysis_or_topology_review'
    if p[0] in FORMAL_DATA:
        return 'formal_syntax_computability_review'
    if roots & FINITE_DATA or 'finite' in tags or ns in FINITE_DATA or (len(p)>1 and p[0]=='Data' and p[1] in FINITE_DATA) or p[0]=='Combinatorics':
        return 'finite_data_encoding_review'
    if roots & SIGNED_DATA or {'integer','rational'} & set(tags) or ns in SIGNED_DATA or (len(p)>1 and p[0]=='Data' and p[1] in SIGNED_DATA):
        return 'signed_rational_encoding_review'
    if ns=='Nat' or 'nat' in tags or 'Nat' in roots or p[0]=='NumberTheory' or p[:2]==['Data','Nat']:
        return 'natural_number_hidden_structure_review'
    if p[0] in {'Algebra','RingTheory','FieldTheory','GroupTheory','LinearAlgebra','RepresentationTheory','Geometry','Order'}:
        return 'abstract_algebra_or_order_review'
    if 'set' in tags or 'higher_structures' in tags or 'generic_type' in tags or 'functions' in tags or 'typeclass' in tags or p[0]=='Logic':
        return 'higher_order_generic_review'
    return 'unassessed_review'

def load_footprints(path):
    if not path:return {}
    op=gzip.open if str(path).endswith('.gz') else open
    r={}
    with op(path,'rt',encoding='utf8') as f:
        for line in f:
            mod,rows=json.loads(line)
            mod=mod.removeprefix('Mathlib.').replace('.','/')
            for row in rows:
                name,kind,typ,*body=row
                # Footprints have separate body evidence for Prop-valued defs.
                if len(typ)!=2:raise ValueError(f'Invalid footprint: {name}')
                r[(mod,name)] = (typ,body[0] if body and body[0] else None)
    return r

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--catalog',type=Path,required=True)
    ap.add_argument('--mathlib',type=Path,required=True)
    ap.add_argument('--review',type=Path,required=True)
    ap.add_argument('--footprints',type=Path)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    cat=args.catalog
    manifest=read_json(cat/'sources/mathlib.json')
    actual=subprocess.check_output(['git','-C',str(args.mathlib),'rev-parse','HEAD'],text=True).strip()
    assert actual==manifest['revision'],(actual,manifest['revision'])
    comparison=read_json(cat/'sources/comparisons.json')
    assert comparison['mathlib']==actual
    exact={x['name']:x for x in comparison['declarations']}
    assert all(x['axioms']==[] and x['premises']==[] for x in exact.values())
    targets={x[0]:x[1:] for x in read_json(cat/'sources/targets.json')}
    counterparts=dict(read_json(cat/'sources/counterparts.json'))
    assert not exact.keys()&counterparts.keys()
    assert set(exact)|set(counterparts) <= set(targets)
    types=read_json(cat/'sources/type-dependencies.json')
    assert types['revision']==actual
    type_axioms=dict(types['types'])
    review=read_json(args.review)
    assert review['mathlib_revision']==actual
    reviews={(x['path'],x['name']):x for x in review['records']}
    assert len(reviews)==len(review['records'])
    footprints=load_footprints(args.footprints)
    out=args.output;out.mkdir(parents=True,exist_ok=True)
    counters=collections.Counter(); theorem_status=collections.Counter()
    lanes=collections.defaultdict(collections.Counter)
    review_status=collections.Counter()
    lexical_tags=collections.Counter()
    verified_blob_count=0; out_of_range_locations=[]; headers_found=0
    seen_reviews=set(); matched_targets=set(); matched_exacts=set()
    slot_kinds=collections.Counter()
    seen_footprints=set()
    # Gzip NDJSON permits all slots without large browser bundles.
    with (out/'slots.ndjson.gz').open('wb') as raw, gzip.GzipFile(fileobj=raw,mode='wb',mtime=0) as stream:
        for chunk,expected_hash in sorted(manifest['chunks'].items()):
            data=(cat/'docs/catalog'/f'{chunk}.js').read_bytes()
            assert sha(data)==expected_hash,chunk
            text=data.decode('utf8')
            assert text.startswith(WRAPPER) and text.endswith('])\n'),chunk
            slug,files=json.loads('['+text[len(WRAPPER):-2]+']')
            assert slug==chunk
            for path,blob,imports,decls in files:
                source=(args.mathlib/'Mathlib'/f'{path}.lean').read_bytes()
                # Windows Git checkouts may translate LF to CRLF. Only accept
                # the canonicalized bytes when they hash to the exact pinned Git blob.
                if blob_hash(source)!=blob and b'\r\n' in source:
                    source=source.replace(b'\r\n',b'\n')
                assert blob_hash(source)==blob,path
                lines=source.decode('utf8').splitlines()
                verified_blob_count+=1
                for decl in decls:
                    name,line,kind,*rest=decl
                    cls=rest[1] if kind=='t' else ('unresolved' if kind=='?' else None)
                    assert kind in {'t','d','?'}
                    assert line>0
                    if line>len(lines):out_of_range_locations.append({'path':path,'name':name,'catalog_line':line,'file_lines':len(lines)})
                    slot_kinds[kind]+=1
                    key=(path,name)
                    mr=reviews.get(key)
                    if mr:
                        assert mr['line']==line and mr['kind']==kind,key
                        seen_reviews.add(key)
                    fp=footprints.get(key)
                    if fp:seen_footprints.add(key)
                    header=strip_header(lines,line)
                    if header and name.split('.')[-1] not in header:header=None
                    if header:headers_found+=1
                    tags=surface_tags(header)
                    lane=route(path,name,cls,tags,fp)
                    record={'name':name,'path':path,'line':line,'kind':kind,
                        'direct_syntax':cls,'research_lane':lane,
                        'candidate_evidence':'manual_source_review' if mr else ('elaborated_footprint' if fp else ('source_header_lexical' if header else 'source_path_and_name')),
                        'source_blob_sha1':blob,'source_line_in_range':line<=len(lines),'surface_tags':tags,
                        'formal_equivalence':'not_established','pa_certificate':'not_established'}
                    if header:record['surface_header']=header[:1500]
                    if name in exact and kind=='t':
                        e=exact[name];assert cls=='arithmetic';matched_exacts.add(name)
                        assert name in targets and e['task']==targets[name][0]
                        record.update(formal_equivalence='exact_type_match_recorded',pa_certificate='recorded_replay',
                                      proof_evidence={'task':e['task'],'bridge':e['bridge'],'replay':e['replay'],'id':e['id'],'premises':e['premises'],'axioms':e['axioms']})
                        status='exact_pa_port_recorded'
                    elif name in counterparts and kind=='t':
                        assert cls=='arithmetic'
                        record.update(pa_certificate='recorded_pa_translation',proof_evidence={'id':counterparts[name]})
                        status='pa_translation_proved_exact_bridge_pending'
                    elif kind=='t' and cls=='arithmetic':
                        status='recognized_target_proof_pending'
                    elif kind=='t' and cls=='nat':
                        status='nat_surface_grammar_gap'
                    elif kind=='t':
                        status='unassessed_outside_direct_grammar'
                    elif kind=='?':
                        status='unresolved_source_slot'
                    else:
                        status='non_theorem_declaration'
                    if kind=='t' and cls=='arithmetic':
                        assert name in targets
                        matched_targets.add(name)
                        record['target_sha256'],record['target_ops']=targets[name]
                        record['source_type_axiom_dependencies']=type_axioms[name]
                    if mr:
                        record['manual_review']=mr
                        if mr.get('formal_equivalence'):
                            assert record['formal_equivalence']=='not_established'
                            record['formal_equivalence']=mr['formal_equivalence']
                        review_status[mr['review_status']]+=1
                        if mr.get('formal_equivalence')=='definitional_bridge_locally_verified':
                            assert status=='nat_surface_grammar_gap'
                            status='nat_bridge_locally_verified_PA_certificate_pending'
                        pr=mr.get('scope_pa_replay')
                        if pr:
                            assert kind=='t' and status not in {'exact_pa_port_recorded','pa_translation_proved_exact_bridge_pending'}
                            ep=cat/pr['evidence_path']; receipt=read_json(ep)
                            assert receipt['theory']=='pa' and receipt['verification']['kernel'] and pr['kernel'] and pr['standalone']
                            assert receipt['zeroAxiomDeclarations']==pr['zero_axiom_declarations'] and len(pr['zero_axiom_declarations'])==6
                            for field,filename in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:
                                source_path=cat/pr[field+'_path'] if pr.get(field+'_path') else ep.parent/filename
                                assert receipt['sha256'][field]==pr[field+'_sha256']==sha(source_path.read_bytes().replace(b'\r\n',b'\n'))
                            record['pa_certificate']='scope_replay_verified'
                            status='nat_bridge_PA_replay_verified_exact_import_pending' if cls=='nat' else 'scope_PA_replay_verified_exact_import_pending'
                            exact_scope=pr.get('exact_import')
                            if exact_scope:
                                assert exact_scope['kernel'] and exact_scope['fresh_import'] and exact_scope['axioms']==[] and exact_scope['additional_premises']==[]
                                for f,h in [('comparison_path','comparison_sha256'),('fresh_import_path','fresh_import_sha256')]:
                                    assert sha((cat/exact_scope[f]).read_bytes().replace(b'\r\n',b'\n'))==exact_scope[h]
                                record['formal_equivalence']='scope_exact_type_import_verified'
                                status='scope_exact_pa_port_recorded'
                    if fp:
                        record['elaborated_footprint']={'type_domain_heads':fp[0][0],'type_constants':fp[0][1]}
                        if fp[1]:
                            record['elaborated_footprint'].update(body_domain_heads=fp[1][0],body_constants=fp[1][1])
                    record['status']=status
                    counters[status]+=1
                    if kind!='d':theorem_status[status]+=1
                    lanes[lane][kind]+=1
                    if kind=='t':lexical_tags.update(tags)
                    stream.write((compact(record)+'\n').encode())
    assert verified_blob_count==manifest['stats']['files']
    assert slot_kinds=={'t':manifest['stats']['theorems'],'d':manifest['stats']['others'],'?':manifest['stats']['unresolved']},slot_kinds
    assert matched_exacts==set(exact)
    assert matched_targets==set(targets)
    assert seen_reviews==set(reviews)
    summary={'mathlib_revision':actual,'peanis_pin':comparison['peanis'],'source_files_blob_verified':verified_blob_count,
        'slots':dict(slot_kinds),'headers_extracted':headers_found,'source_location_out_of_range':out_of_range_locations,'all_theorem_slots':slot_kinds['t']+slot_kinds['?'],
        'theorems_and_unresolved_by_status':dict(theorem_status),
        'all_declarations_by_research_lane':{k:dict(v) for k,v in sorted(lanes.items())},
        'surface_tags_theorems_nonexclusive':dict(lexical_tags),
        'manual_review_counts':dict(review_status),
        'footprints_received':len(footprints),'footprints_matched':len(seen_footprints),
        'definitions_with_manual_external_equivalence':[r['name'] for r in reviews.values() if r['kind']=='d' and r.get('formal_equivalence')],
        'coverage':{'verified_ports_ledger':len(exact),'denominator_all_source_theorem_slots':slot_kinds['t']+slot_kinds['?'],
            'exact_PA_provability_denominator':None,'verified_PA_port_lower_bound_percent':len(exact)/(slot_kinds['t']+slot_kinds['?'])*100,
            'recognized_target_implementation_percent':len(exact)/len(targets)*100},
        'limitations':['Out-of-range catalog line numbers (if any) are reported and no surface header is assigned. Research lanes are heuristic routing labels, not evidence of PA expressibility, PA equivalence, provability, or impossibility.',
            'A source header omits implicit section context and elaboration. A marker can refer to a name or notation rather than a bound type.',
            'An elaborated footprint is an index of symbols/domains, not an interpretation or a semantic bridge.',
            'Existing comparison and counterpart ledgers were checked structurally and pinned to the source, not replayed by this cloud run.',
            'A definition is not a theorem claim. External semantic bridges are counted separately from PA certificates.',
            'No decidable general procedure identifies every PA-provable statement or every choice-free reformulation; the exact denominator remains open.']}
    (out/'summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    (out/'reviews.json').write_text(json.dumps(review,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print(json.dumps(summary,ensure_ascii=False,indent=2))
if __name__=='__main__':main()
