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
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('length_takeUntil_le_length',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).length≤p.length`,`intro V G inst x a b p h
exact takeLenLePA ${R} p x h`),
c('length_dropUntil_le_length',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} (p:G.Walk a b) (h:x∈p.support),(dropUntilCF p x h).length≤p.length`,`intro V G inst x a b p h
exact dropLenLePA ${R} p x h`),
c('length_takeUntil_lt_length',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (h:x∈p.support),x≠b→(takeUntilCF p x h).length<p.length`,`intro V G inst x a b p h hne
exact takeLenLtPA ${R} p x h hne`),
c('length_dropUntil_lt_length',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (h:x∈p.support),x≠a→(dropUntilCF p x h).length<p.length`,`intro V G inst x a b p h hne
exact dropLenLtPA ${R} p x h hne`),
c('getVert_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {x:V} [DecidableEq V] {a b:V} {n:Nat} {p:G.Walk a b} (h:x∈p.support),n≤(takeUntilCF p x h).length→(takeUntilCF p x h).getVert n=p.getVert n`,`intro V G x inst a b n p h hn
exact takeVertPA ${R} p x h n hn`),
c('getVert_length_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {a b x:V} [DecidableEq V] {p:G.Walk a b} (h:x∈p.support),p.getVert (takeUntilCF p x h).length=x`,`intro V G a b x inst p h
exact takeLastVertPA ${R} p x h`),
c('getVert_lt_length_takeUntil_ne',`∀ {V:Type u} {G:SimpleGraph V} {a b x:V} [DecidableEq V] {n:Nat} {p:G.Walk a b} (h:x∈p.support),n<(takeUntilCF p x h).length→p.getVert n≠x`,`intro V G a b x inst n p h hn
exact takeBeforeNePA ${R} p x h n hn`),
c('getVert_le_length_takeUntil_eq_iff',`∀ {V:Type u} {G:SimpleGraph V} {a b x:V} [DecidableEq V] {n:Nat} {p:G.Walk a b} (h:x∈p.support),n≤(takeUntilCF p x h).length→(p.getVert n=x↔n=(takeUntilCF p x h).length)`,`intro V G a b x inst n p h hn
exact takeVertEqIffPA ${R} p x h n hn`),
c('nil_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).Nil↔a=x`,`intro V G b x a inst p h
exact nilTakePA ${R} p x h`),
c('takeUntil_first',`∀ {V:Type u} {G:SimpleGraph V} {b a:V} [DecidableEq V] (p:G.Walk a b),takeUntilCF p a (startMemPA ${R} p)=Walk.nil`,`intro V G b a inst p
exact takeFirstPA ${R} p (startMemPA ${R} p)`),
c('dropUntil_first',`∀ {V:Type u} {G:SimpleGraph V} {b a:V} [DecidableEq V] (p:G.Walk a b) (h:a∈p.support),dropUntilCF p a h=p`,`intro V G b a inst p h
exact dropFirstPA ${R} p h`),
c('isSubwalk_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).IsSubwalk p`,`intro V G b x a inst p h
exact subwalkTakeUntilPA ${R} p x h`),
c('isSubwalk_dropUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),(dropUntilCF p x h).IsSubwalk p`,`intro V G b x a inst p h
exact subwalkDropUntilPA ${R} p x h`),
c('mem_support_iff_exists_append',null,`intro V G a b x p
exact memSupportAppendWitnessPA ${R} p`),
c('mem_support_iff_exists_getVert',null,`intro V G x a b p
exact memSupportGetVertWitnessPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-find-consequences',sharedReceipt:'walk-find',host,cases,description:'Actual finite first vertex split minimality, strict/bounded segment length, native subwalk and initial-vertex facts, finite membership iff indexed vertex or concatenation witness. PA first-index successor/ordering, minimum/subtraction and full dependent walk reconstruction.'})
