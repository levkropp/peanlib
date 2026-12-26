"""Read-only diagnostic of source-location omissions in the pinned Lean inventory.
No baseline update or coverage credit. Run with a pinned compiler-produced
declarations.ndjson, Mathlib checkout and Peanlib checkout, plus an output path.
"""
import argparse, collections, hashlib, json, re
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument("scan", type=Path)
parser.add_argument("mathlib", type=Path)
parser.add_argument("peanlib", type=Path)
parser.add_argument("output", type=Path)
args=parser.parse_args()
library=args.mathlib/".lake/build/lib/lean"
global_catalog=set()
for p in (args.peanlib/"docs/catalog").glob("*.js"):
    txt=p.read_text(encoding="utf8")
    prefix="globalThis.PeanlibIndex.add("
    assert txt.startswith(prefix)
    slug,files=json.loads("["+txt[len(prefix):-2]+"]")
    for file,blob,imports,decls in files:
        global_catalog.update(d[0] for d in decls)
totals=collections.Counter()
verified=[]
handwritten=[]
translation=[]
aliases=[]
multiline=[]
seen=set()
for line in args.scan.open(encoding="utf8"):
    module,rows=json.loads(line)
    p=library/Path(*module.split(".")).with_suffix(".ilean")
    if not p.is_file(): continue
    idx=json.loads(p.read_text(encoding="utf8"))
    env_thms={r[0] for r in rows if r[1]=="t"}
    miss=env_thms-set(idx["decls"])
    totals["environment_theorem_constants"]+=len(env_thms)
    totals["missing_from_ilean_decls"]+=len(miss)
    if not miss: continue
    src=args.mathlib/Path(*module.split(".")).with_suffix(".lean")
    lines=src.read_text(encoding="utf8").splitlines() if src.is_file() else []
    for key,ref in idx["references"].items():
        if not isinstance(ref,dict) or not ref.get("definition"):continue
        k=json.loads(key).get("c",{})
        name=k.get("n")
        if name not in miss or k.get("m")!=module:continue
        loc=ref["definition"]
        totals["missing_with_own_module_reference_definition"]+=1
        row=lines[loc[0]] if loc and loc[0]<len(lines) else ""
        m=re.search(r"\b(?:theorem|lemma)\s+([^\s:{(\[=]+)",row)
        if m:
            totals["reference_on_theorem_or_lemma_declaration_line"]+=1
            declared=m.group(1)
            if name==declared or name.endswith("."+declared):
                totals["matching_explicit_source_identifier"]+=1
                if name not in global_catalog:
                    totals["matching_explicit_identifier_globally_unindexed"]+=1
                    verified.append({"module":module,"source":name,"source_line":loc[0]+1,"reference_definition":loc,"declared_identifier":declared,"private":name.startswith("_private.")})
        if name in global_catalog:
            continue
        assert name not in seen, f"duplicate globally unindexed candidate name {name}"
        seen.add(name)
        if loc[0]!=loc[2] or loc[0]>=len(lines):
            continue
        start_col,end_col=loc[1],loc[3]
        token=row[start_col:end_col].strip()
        ident_matches=bool(token and (name==token or name.endswith("."+token)))
        info={"module":module,"source":name,"source_line":loc[0]+1,"reference_definition":loc,"source_token":token,"private":name.startswith("_private.")}
        if len(loc)==4 and ident_matches:
            prefix=row[:start_col]
            if re.search(r"\b(?:theorem|lemma)\s+$",prefix):
                handwritten.append(info)
                continue
            if not prefix.strip():
                prior=next((lines[i] for i in range(loc[0]-1,max(-1,loc[0]-5),-1) if lines[i].strip()),"")
                if re.search(r"\b(?:theorem|lemma)\s*$",prior):
                    multiline.append(info)
                    continue
            if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|nonrec|scoped|local)\s+)*(alias|export)\b",prefix):
                aliases.append(info)
                continue
        if len(loc)==5 and m:
            declared=m.group(1)
            if name==declared or name.endswith("."+declared):
                info["generated_from"]=loc[4]
                info["declared_identifier_on_origin_line"]=declared
                translation.append(info)
for category,rows in [("handwritten_exact_identifier",handwritten),("handwritten_multiline",multiline),("translation_origin_identifier",translation),("explicit_alias_or_export_identifier",aliases)]:
    assert len({r["source"] for r in rows})==len(rows)
    totals[category]=len(rows)
    totals[category+"_private"]=sum(r["private"] for r in rows)
src={"status":"review only; no baseline or coverage changes","scan_sha256":hashlib.sha256(args.scan.read_bytes()).hexdigest(),"counts":dict(totals),"initial_suffix_match_candidates":verified,"direct_handwritten_exact_candidates":handwritten,"multiline_candidates":multiline,"generated_translation_candidates":translation,"alias_export_candidates":aliases}
args.output.write_text(json.dumps(src,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
print(json.dumps(totals,indent=2))
