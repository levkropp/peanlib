import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=f=>read('survey/'+f+'.lean.inc')
const host='import Mathlib.Computability.ContextFreeGrammar\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+['ScopeListSums','ScopeCFGRewriteLayout','ScopeCFGRewriteExact','ScopeCFGRewriteReverse'].map(inc).join('\n')+'\nopen Peanlib.CFGRewrite\nuniverse u v\n'
const c=(source,type,proof)=>['cfg_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const ctx='∀ {T:Type u} {N:Type v} {r:ContextFreeRule T N} {l s:List (Symbol T N)},'
const rctx='∀ {T:Type u} {N:Type v},'
const rev='(ContextFreeRule.reverse : ContextFreeRule T N → ContextFreeRule T N)'
const cases=[
 c('ContextFreeRule.reverse_reverse',rctx+'∀ r:ContextFreeRule T N,r.reverse.reverse=r','intro T N r\nexact ruleRevInvPA Replay.exportedNegative r'),
 c('ContextFreeRule.reverse_involutive',rctx+'Function.Involutive '+rev,'intro T N\nexact ruleRevInvPA Replay.exportedNegative'),
 c('ContextFreeRule.reverse_bijective',rctx+'Function.Bijective '+rev,'intro T N\nexact ⟨ruleRevInjPA Replay.exportedNegative,ruleRevSurjPA Replay.exportedNegative⟩'),
 c('ContextFreeRule.reverse_injective',rctx+'Function.Injective '+rev,'intro T N\nexact ruleRevInjPA Replay.exportedNegative'),
 c('ContextFreeRule.reverse_surjective',rctx+'Function.Surjective '+rev,'intro T N\nexact ruleRevSurjPA Replay.exportedNegative'),
 c('ContextFreeRule.Rewrites.reverse',ctx+'r.Rewrites l s → r.reverse.Rewrites l.reverse s.reverse','intro T N r l s h\nexact rewriteReversePA Replay.exportedNegative h'),
 c('ContextFreeRule.rewrites_reverse',ctx+'r.reverse.Rewrites l.reverse s.reverse ↔ r.Rewrites l s','intro T N r l s\nexact rewriteReverseIffPA Replay.exportedNegative'),
 c('ContextFreeRule.rewrites_reverse_comm',ctx+'r.reverse.Rewrites l s ↔ r.Rewrites l.reverse s.reverse','intro T N r l s\nexact rewriteReverseCommPA Replay.exportedNegative')
]
await groupedCohort({stage:process.argv[2],taskId:'cfg_reverse_1c4975e6ad3fb617',cohort:'cfg-reverse',host,cases,description:'PA bounded append index partition and reverse complement existence. Native generic list reverse index read and finite extensional reconstruction prove full double-rule reversal and exact injection/surjection/involution. Rule rewriting reversal transports the verified complete prefix/center/payload/suffix graph. Arbitrary terminal/nonterminal universes retained, no whole function equality.'})
