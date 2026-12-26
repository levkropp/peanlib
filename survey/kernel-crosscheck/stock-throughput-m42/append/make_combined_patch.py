from pathlib import Path
import difflib
P=Path.home()/'peanlib';R=Path(__file__).resolve().parent;inline=R/'candidate';combined=R/'candidate-combined';combined.mkdir(exist_ok=True)
helper=(inline/'supplemental-append-audit.mjs').read_text(encoding='utf8');plan=(inline/'type-probe-plan.mjs').read_text(encoding='utf8')
(combined/'supplemental-append-audit.mjs').write_text(helper,encoding='utf8',newline='\n')
(combined/'type-probe-plan.mjs').write_text(plan,encoding='utf8',newline='\n')
def modify(s):
 s=s.replace("import {supplementalCoverage} from '../tools/scope-coverage.mjs'","import {supplementalCoverage} from '../tools/scope-coverage.mjs'\nimport {validateSupplementalAppend} from './supplemental-append-audit.mjs'")
 old=""" const ledger=json('sources/scope-evidence.json'),empty=new Map(),base=supplementalCoverage(catalogue,empty,empty,ledger),existing=new Map(ledger.entries.map(e=>[e.source,e]))
 const fresh=entries.filter(e=>{const prev=existing.get(e.source);if(prev)return true;assert.deepEqual(prev,e);return false}),merged=supplementalCoverage(catalogue,empty,empty,{...ledger,entries:[...ledger.entries,...fresh]});assert.equal(merged.exact.length,base.exact.length+fresh.length);assert.deepEqual(merged.pending,base.pending)
"""
 # Actual current runners return false for existing identical source.
 old=old.replace("if(prev)return true;assert.deepEqual(prev,e);return false","if(prev)return true;assert.deepEqual(prev,e);return false")
 actual=""" const ledger=json('sources/scope-evidence.json'),empty=new Map(),base=supplementalCoverage(catalogue,empty,empty,ledger),existing=new Map(ledger.entries.map(e=>[e.source,e]))
 const fresh=entries.filter(e=>{const prev=existing.get(e.source);if(!prev)return true;assert.deepEqual(prev,e);return false}),merged=supplementalCoverage(catalogue,empty,empty,{...ledger,entries:[...ledger.entries,...fresh]});assert.equal(merged.exact.length,base.exact.length+fresh.length);assert.deepEqual(merged.pending,base.pending)
"""
 new=""" const ledger=json('sources/scope-evidence.json')
 // Worker-only optional disjoint append audit. Full existing ledger is
 // always verified; every additional artifact enters the same coverage
 // validator. Independent full merged release validation is unchanged.
 const {fresh}=validateSupplementalAppend({catalog:catalogue,ledger,entries,coverage:supplementalCoverage,
   incremental:process.env.PEANLIB_INCREMENTAL_APPEND_AUDIT==='1'})
"""
 assert s.count(actual)==1
 return s.replace(actual,new)
def diff(old,new,name):
 return list(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='a/survey/'+name,tofile='b/survey/'+name))
def added(s,name):
 return list(difflib.unified_diff([],s.splitlines(keepends=True),fromfile='/dev/null',tofile='b/survey/'+name))
a=[];b=[];c=[]
for name in ['scope-grouped-runner.mjs','scope-grouped-universe-runner.mjs']:
 old=(P/'survey'/name).read_text(encoding='utf8')
 mid=(inline/name).read_text(encoding='utf8')
 new=modify(mid)
 (combined/name).write_text(new,encoding='utf8',newline='\n')
 a+=diff(old,new,name)
 b+=diff(mid,new,name)
 c+=diff(old,modify(old),name)
a+=added(plan,'type-probe-plan.mjs')+added(helper,'supplemental-append-audit.mjs')
b+=added(helper,'supplemental-append-audit.mjs')
c+=added(helper,'supplemental-append-audit.mjs')
for name,p in [('inline-plus-append.patch',a),('append-after-inline.patch',b),('append-only.patch',c)]:
 (R/name).write_text(''.join(p),encoding='utf8',newline='\n')
