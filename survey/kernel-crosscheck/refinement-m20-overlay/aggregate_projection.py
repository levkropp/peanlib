from pathlib import Path
import collections,json
text=Path("ProjectionTrace.log").read_text("utf-8-sig")
events={kind:[] for kind in ("PROJ_TYPE","PROJ_FIELD","PROJ_REDUCE")}
for line in text.splitlines():
 if not line.startswith("PROJ_"):continue
 kind,*xs=line.split("\t");assert kind in events;events[kind].append(xs)
summary={}
for kind,rows in events.items():
 good=sum(x[-1]=="true" for x in rows)
 summary[kind]={"events":len(rows),"success":good,"failure_or_stuck":len(rows)-good,"by_struct_index":[{"struct":s,"index":i,"count":n} for (s,i),n in collections.Counter((x[0],int(x[1])) for x in rows).items()]}
 if kind=="PROJ_TYPE":
  assert all(len(x)==10 for x in rows)
  summary[kind].update({"used_prior_fields":sum(int(x[6]) for x in rows),"prop_type":sum(x[7]=="true" for x in rows),"prop_checks":sum(int(x[8]) for x in rows),"metadata_shapes":[{"shape":list(q),"count":n}for q,n in collections.Counter(tuple(x[2:-1]) for x in rows).items()]})
 if kind=="PROJ_FIELD":
  assert all(len(x)==8 for x in rows)
  summary[kind].update({"matched_induct":sum(x[6]=="true" for x in rows),"successful_exact_arity":sum(x[-1]=="true" and int(x[3])==int(x[4])+int(x[5]) for x in rows),"successful_fields":sum(x[-1]=="true" and int(x[1])<int(x[5]) for x in rows),"metadata_shapes":[{"shape":list(q),"count":n}for q,n in collections.Counter(tuple(x[2:]) for x in rows).items()]})
 if kind=="PROJ_REDUCE":
  assert all(len(x)==4 for x in rows)
  summary[kind]["string_branch"]=sum(x[2]=="true" for x in rows)
Path("ProjectionSummary.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({k:{a:b for a,b in v.items() if a!="metadata_shapes"}for k,v in summary.items()},indent=2))

