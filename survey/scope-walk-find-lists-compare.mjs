import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const wc=p(read('survey/finite-data/walk-index/receipt/Replay.lean'))
const pc=p(read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const type=(kind,role)=>{let expr=kind[0]==='take'?'takeUntilCF p x h':'dropUntilCF p x h';let field=kind[1];let rel=role==='prefix'?'<+:':role==='suffix'?'<:+':'⊆';return '∀ {V:Type u} {G:SimpleGraph V} {a b x:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),('+expr+').'+field+' '+rel+' p.'+field}
const cases=[]
for(const [field,title] of [['support','support'],['darts','darts'],['edges','edges']])for(const [side,role] of [['take','prefix'],['drop','suffix']]){
  const k=[side,field]
  const cap=field[0].toUpperCase()+field.slice(1),func=field+(side==='take'?'TakePrefixPA':'DropSuffixPA')
  const source=field+'_'+side+'Until_'+role+'_'+field
  // Decomp source variables ordered {v w u}; a,b,x here are start,end,target.
  cases.push(c(source,type(k,role),`intro V G a b x inst p h
exact ${func} ${R} p x h`))
  cases.push(c(field+'_'+side+'Until_subset_'+field,type(k,'subset'),`intro V G a b x inst p h z hz
exact ${side==='take'?'prefixSubsetCF':'suffixSubsetCF'} (${func} ${R} p x h) z hz`))
}
cases.push(c('count_support_takeUntil_eq_one',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} (p:G.Walk a b) (h:x∈p.support),dCount x (takeUntilCF p x h).support=1`,`intro V G inst x a b p h
exact takeCountOnePA ${R} p x h`))
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-find-lists',sharedReceipt:'walk-find',host,cases,description:'Actual first-hit finite support/dart/edge prefix and suffix, subset witnesses and exact single count of first-hit vertex. PA minimum/index comparison and first-marker completeness certify no preceding hits; native finite count recurrence.'})
