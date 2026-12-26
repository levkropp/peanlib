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
const baseHost=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists\n').replaceAll('→',' → ')
const host=baseHost+'\nset_option linter.style.haveILetI false\n'+read('survey/ScopeWalkBypass.lean.inc')+'\nopen Peanlib.WalkBypass\n'
const c=(name,type,proof)=>{const source='SimpleGraph.Walk.'+name;return ['bypass_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]}
const ctx='∀ {V:Type u} {G:SimpleGraph V} {a b:V} [DecidableEq V] (p:G.Walk a b),'
const cyc='∀ {V:Type u} {G:SimpleGraph V} {a:V} [DecidableEq V] (p:G.Walk a a),'
const cases=[]
for(const field of ['support','darts','edges']){
 const cap=field[0].toUpperCase()+field.slice(1)
 const sub=ctx+'List.Sublist (bypassCF p).'+field+' p.'+field
 const subset=ctx+'(bypassCF p).'+field+' ⊆ p.'+field
 const f='bypass'+cap+'PA'
 cases.push(c(field+'_bypass_sublist_'+field,sub,'intro V G a b inst p\nexact '+f+' Replay.exportedNegative p'))
 for(const name of [field+'_bypass_subset_'+field,field+'_bypass_subset',field+'_toPath_subset_'+field,field+'_toPath_subset'])cases.push(c(name,subset,'intro V G a b inst p x hx\nexact ('+f+' Replay.exportedNegative p).subset hx'))
 const cf='cycle'+cap+'PA'
 cases.push(c(field+'_cycleBypass_sublist_'+field,cyc+'List.Sublist (cycleBypassCF p).'+field+' p.'+field,'intro V G a inst p\nexact '+cf+' Replay.exportedNegative p'))
 if(field==='edges')for(const name of ['edges_cycleBypass_subset_edges','edges_cycleBypass_subset'])cases.push(c(name,cyc+'(cycleBypassCF p).edges ⊆ p.edges','intro V G a inst p x hx\nexact (cycleEdgesPA Replay.exportedNegative p).subset hx'))
}
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-bypass-sublists',sharedReceipt:'walk-find',host,cases,description:'Actual clean normalized finite loop-removal algorithm. At each recursive step the certified PA first-hit suffix deletion graph reconstructs remaining support vertices and exact arrow/edge payloads; inductive sublist composition gives full original bypass and cycleBypass sublists/subsets, including scalar projections of native toPath. Exact raw source proof types checked separately; no quotient equality inference.'})