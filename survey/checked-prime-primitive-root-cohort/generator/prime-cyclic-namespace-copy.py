from pathlib import Path
import re,hashlib,json,sys
p=Path(sys.argv[1] if len(sys.argv)>1 else '.work/prime-cyclic-split-exact')
modules=['Replay','PrimitiveEulerLinked','PrimitiveUnityLinked','PrimitiveOrdersLinked','PrimitiveLucasLinked','PrimitiveFLTLinked','PrimitivePPLinked','PrimitiveAllLinked','PrimitiveReachLinked','PrimitiveRootFormal']
mapping={'Peanis':'PrimitiveRootPA.Peanis','PeanisMeta':'PrimitiveRootPA.PeanisMeta','peanis_table':'primitive_root_pa_table', **{m:'PrimitiveRootIso'+m for m in modules}}
pat=re.compile(r'\b(?:'+'|'.join(sorted(mapping,key=len,reverse=True))+r')\b')
sha=lambda data:hashlib.sha256(data).hexdigest()
records=[]
for m in modules:
 src=p/(m+'.lean'); dst=p/(mapping[m]+'.lean')
 raw=src.read_bytes(); result=pat.sub(lambda x:mapping[x.group(0)],raw.decode()).encode()
 dst.write_bytes(result)
 records.append({'canonical':src.name,'canonicalSha256':sha(raw),'namespaced':dst.name,'namespacedSha256':sha(result)})
(p/'namespace-isolation.json').write_text(json.dumps({'substitution':mapping,'files':records},indent=2)+'\n')
for name in ['PrimitiveRootExact','PrimitiveRootFresh_cyclicPrime','PrimitiveRootFresh_lucasReverse','PrimitiveRootFresh_lucasIff']:
 src=p/(name+'.lean')
 raw=src.read_text()
 src.write_text(pat.sub(lambda x:mapping[x.group(0)],raw))
