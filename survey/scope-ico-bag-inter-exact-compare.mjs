import {groupedPositiveCohort} from './scope-grouped-positive-upgrade-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Arithmetic')+'\n'+read('survey/ScopeIcoBagClean.lean.inc')+'\nopen Peanlib.ScopeIco Peanlib.IcoBagClean\n'
const type='∀ (n m l:Nat),bagNat (List.Ico n m) (List.Ico m l)=[]'
const cases=[['scope_ico_bag_inter_exact','List.Ico.bagInter_consecutive',type,'\n  intro n m l\n  apply bagEmptyCF\n  intro x hx hy\n  exact Replay.arithmetic n m l (m-n) (l-m) x (subGraph n m) (subGraph m l) ((icoMemIndex n m x).mp hx) ((icoMemIndex m l x).mp hy)']]
await groupedPositiveCohort({stage:process.argv[2],taskId:'scope_ico_bag_inter',cohort:'ico-bag-inter-exact',sharedReceipt:true,host,cases,description:'Exact match of historically pending immutable PA adjoining interval disjointness proof. Native explicit instBEqOfDecidableEq bagInter sparse matcher is kernel-defeq to clean recursor; disjoint membership gives empty intersection by finite recursion.'})
