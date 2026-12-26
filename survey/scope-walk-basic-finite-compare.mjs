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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'


const cases=[
c('eq_of_length_eq_zero',null,`intro V G a b p h
exact walkZeroEndpointPA ${R} h`),
c('adj_of_length_eq_one',null,`intro V G a b p h
exact walkOneAdjPA ${R} h`),
c('exists_length_eq_zero_iff',null,`intro V G a b
exact walkExistsZeroPA ${R}`),
c('exists_length_eq_one_iff',null,`intro V G a b
exact walkExistsOnePA ${R}`),
c('eq_of_length_le_one',null,`intros
apply walkShortUniquePA ${R} <;> assumption`),
c('support_injective',null,`intro V G a b p q e
exact walkExtSupportPA ${R} p q e`),
c('darts_injective',null,`intro V G a b p q e
exact walkExtDartsPA ${R} p q e`),
c('ext_getVert_le_length',null,`intro V G a b p q h he
exact walkExtIndexPA ${R} h he`),
c('ext_getVert',null,`intro V G a b p q h
exact walkExtAllPA ${R} h`),
c('support_ne_nil',null,`intro V G a b p
exact walkSupportNonNilPA ${R} p`),
c('nil_iff_support_eq',null,`intro V G a b p
exact walkNilSupportPA ${R}`),
c('darts_eq_nil',null,`intro V G a b p
exact walkDartsEmptyPA ${R}`),
c('edges_eq_nil',null,`intro V G a b p
exact walkEdgesEmptyPA ${R}`),
c('exists_nil_iff',null,`intro V G a b
exact walkExistsNilPA ${R}`),
c('start_mem_support',null,`intro V G a b p
exact walkStartMemPA ${R} p`),
c('end_mem_support',null,`intro V G a b p
exact walkEndMemPA ${R} p`),
c('support_nonempty',null,`intro V G a b p
exact ⟨a,walkStartMemPA ${R} p⟩`),
c('end_mem_tail_support',null,`intro V G a b p h
exact walkEndTailMemPA ${R} h`),
c('end_mem_tail_support_of_ne',null,`intro V G a b h p
exact walkEndTailMemPA ${R} (fun hn=>h (walkZeroEndpointPA ${R} ((Peanlib.WalkNilIndex.lenNilCF p).mpr hn)))`),
c('snd_mem_tail_support',null,`intro V G a b p h
exact walkSndTailMemPA ${R} h`),
c('penultimate_mem_dropLast_support',null,`intro V G a b p h
exact walkPenultimateDropMemPA ${R} h`),
c('not_nil_of_ne',null,`intro V G a b p he hp
exact he (walkZeroEndpointPA ${R} ((Peanlib.WalkNilIndex.lenNilCF p).mpr hp))`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-basic-finite',sharedReceipt:'walk-index',host,cases,description:'Original finite walk basic length 0/1 classification, endpoint membership, nil/support/edge emptiness, and full dependent walk equality via complete PA bounded vertices/dart lists; clamped endpoint and adjacent-index contradiction establish equal lengths even for universal index observations.'})
