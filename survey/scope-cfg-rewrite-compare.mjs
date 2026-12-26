import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=f=>read('survey/'+f+'.lean.inc')
const host='import Mathlib.Computability.ContextFreeGrammar\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+['ScopeListSums','ScopeCFGRewriteLayout','ScopeCFGRewriteExact'].map(inc).join('\n')+'\nopen Peanlib.CFGRewrite\nuniverse u v\n'
const c=(source,type,proof)=>['cfg_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const ctx='∀ {T:Type u} {N:Type v} {r:ContextFreeRule T N} {l s:List (Symbol T N)},'
const rew='r.Rewrites l s'
const parts='∃ p q:List (Symbol T N),l=p++[Symbol.nonterminal r.input]++q ∧ s=p++r.output++q'
const cases=[
 c('ContextFreeRule.Rewrites.exists_parts',ctx+rew+' → '+parts,'intro T N r l s h\nexact existsPartsPA Replay.exportedNegative h'),
 c('ContextFreeRule.rewrites_iff',ctx+rew+' ↔ '+parts,'intro T N r l s\nexact rewritesIffPA Replay.exportedNegative'),
 c('ContextFreeRule.Rewrites.nonterminal_input_mem',ctx+rew+' → Symbol.nonterminal r.input ∈ l','intro T N r l s h\nexact inputMemPA Replay.exportedNegative h'),
 c('ContextFreeRule.Rewrites.append_left',ctx+rew+' → ∀ p:List (Symbol T N),r.Rewrites (p++l) (p++s)','intro T N r l s h p\nexact appendLeftPA Replay.exportedNegative h p'),
 c('ContextFreeRule.Rewrites.append_right',ctx+rew+' → ∀ p:List (Symbol T N),r.Rewrites (l++p) (s++p)','intro T N r l s h p\nexact appendRightPA Replay.exportedNegative h p')
]
await groupedCohort({stage:process.argv[2],taskId:'rewrite_split_dc6076fd1717276d',cohort:'cfg-rewrite-split',host,cases,description:'PA complete bounded append index partition with suffix-relative witness. Native context-free rule rewriting yields a finite layout of shared prefix, replacement singleton, full payload and shared suffix by induction. The PA split witness recovers all output indices; extensional finite list reconstruction yields the exact original generic symbol rewrite decomposition and its context closure. No carrier specialization or arbitrary function equality.'})
