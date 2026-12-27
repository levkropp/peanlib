"""Materialize selected public sources only, with explicit original-vs-renamed hashes."""
import pathlib,hashlib,json,re
base=pathlib.Path(__file__).resolve().parent
repo=base.parent.parent.parent/'peanlib-release-cloud'
survey=repo/'survey'; support=base/'support';support.mkdir(exist_ok=True)
rows=[]
def copy(cohort,name,dest=None,rename=None,edit=None):
 p=survey/cohort/name; old=p.read_bytes(); s=old.decode('utf8'); out=dest or p.name
 if rename:
  s=re.sub(r'\bReplay\b',rename,s)
  if p.name=='Replay.lean':
   s=re.sub(r'\bPeanis\b',rename+'Kernel',s)
   s=re.sub(r'\bPeanisMeta\b',rename+'Meta',s)
 if edit:s=edit(s)
 target=support/out;target.write_text(s)
 rows.append({'publicPath':str(p.relative_to(repo)),'publicSHA256':hashlib.sha256(old).hexdigest(),'localPath':'support/'+out,'localSHA256':hashlib.sha256(target.read_bytes()).hexdigest(),'rename':rename,'adaptedImports':bool(edit)})
sc='checked-zsqrtd-scalar-classes-cohort'
for n in ['GraphHost.lean','SignedEncoding.lean','ZsqrtdMulSupport.lean']:copy(sc,n)
for co,host,replay in [(sc,'ClassSupport.lean','ScalarClassReplay'),('checked-zsqrtd-domain-class-cohort','DomainSupport.lean','DomainClassReplay'),('checked-zsqrtd-order-arch-total-extra-cohort','OrderSupport.lean','OrderClassReplay'),('checked-zsqrtd-order-translation-cohort','TranslationSupport.lean','TranslationClassReplay')]:
 copy(co,'Replay.lean',replay+'.lean',rename=replay);copy(co,host,rename=replay)
copy('checked-zsqrtd-order-add-cohort','evidence/ZsqrtdAddReplay.lean')
copy('checked-zsqrtd-order-add-cohort','evidence/ZsqrtdAddExact.lean',edit=lambda s:s.replace('import ZsqrtdOrderExact','import ZsqrtdMulSupport').replace('open Peanlib.ZsqrtdOrderExact Peanlib.ZsqrtdUnitSupport','open Peanlib.ZsqrtdMulSupport').split('open Lean Meta Elab Command in')[0])
for co,mod in [('checked-zsqrtd-order-antisymm-cohort','ZsqrtdAntiReplay'),('checked-zsqrtd-order-strict-cohort','ZsqrtdStrictReplay')]:copy(co,'evidence/'+mod+'.lean')
copy('checked-zsqrtd-order-strict-cohort','evidence/ZsqrtdStrictExact.lean',edit=lambda s:s.split('open Lean Meta Elab Command in')[0])
(base/'materialized-support.json').write_text(json.dumps(rows,indent=2)+'\n')
print('restored',len(rows),'public source modules')
