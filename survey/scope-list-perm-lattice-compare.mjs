import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
import {existsSync,readFileSync} from 'node:fs'
import {join} from 'node:path'
// Reuse published immutable source of the separately audited finite-count
// bridges. Fallback to sibling authorized main checkout during isolated work.
const root='survey/fin-functions-v92/evidence/counterase_204a8d4b8f8dc99e'
const subRoot='survey/fin-functions-v37/evidence/counterase_204a8d4b8f8dc99e'
const readPublished = p => existsSync(p)?read(p):readFileSync(join('..','peanlib',p),'utf8').replace(/\r\n/g,'\n')
const modules=['FinTableBase','FinTableSupport','FinFindClean','FinPredicateSupport','FinCountClean','FinSumClean','NatCountPA','FinDecision','NatCountExtra','ListBoolCount','ListEraseIndex','ListNodupCount','ListDedupCount','ListCountErase','ListBagClean','ListBagInterExact','ListUnionInterExact','ListSubpermCount']
const src=modules.map(n=>readPublished((n==='ListSubpermCount'?subRoot:root)+'/'+n+'.lean'))
const imports=[...new Set(['import Mathlib.Data.List.Perm.Lattice',...src.flatMap(t=>t.split('\n').filter(l=>/^import (Mathlib|Lean)\./.test(l)).map(l=>l.trim()))])]
const host=(imports.join('\n')+'\nimport Replay\nset_option maxHeartbeats 10000000\nset_option linter.unusedVariables false\n'+src.map(t=>t.split('\n').filter(l=>!l.startsWith('import ')&&!l.startsWith('#print axioms ')).map(l=>/^\s*IO\.println "kernel .* definitional identity"/.test(l)?'  pure ()':l).join('\n')).join('\n')+'\n'+read('survey/ScopeListPermLattice.lean.inc')+'\nuniverse u\n').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('≤',' ≤ ').replace(/(?<=\S)<(?=[A-Za-z_0-9(])/g,' < ')
const c=(source,type,intro,proof)=>['perm_lattice_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : LatticeCert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const cf='Peanlib.ListBagClean.bagCF'
const cases=[
c('List.Perm.bagInter_right',`∀ {α:Type u} [DecidableEq α] {l r:List α} (t:List α),l.Perm r→(${cf} l t).Perm (${cf} r t)`,'α inst l r t h','exact permLatticeBagRightPA cert t h'),
c('List.Perm.bagInter_left',`∀ {α:Type u} [DecidableEq α] (l:List α) {t r:List α},t.Perm r→${cf} l t=${cf} l r`,'α inst l t r h','exact permLatticeBagLeftPA cert l h'),
c('List.Perm.bagInter',`∀ {α:Type u} [DecidableEq α] {l r t w:List α},l.Perm r→t.Perm w→(${cf} l t).Perm (${cf} r w)`,'α inst l r t w h g','exact (permLatticeBagRightPA cert t h).trans (permLatticeBagLeftPA cert r g ▸ List.Perm.refl (Peanlib.ListBagClean.bagCF r t))'),
c('List.Perm.bagInter_symm',`∀ {α:Type u} [DecidableEq α] (l r:List α),(${cf} l r).Perm (${cf} r l)`,'α inst l r','exact permLatticeBagSymmPA cert l r'),
c('List.Perm.inter_append','∀ {α:Type u} [DecidableEq α] {l t r:List α},t.Disjoint r→(l.inter (t++r)).Perm (l.inter t++l.inter r)','α inst l t r h','exact permLatticeInterAppendPA cert l t r h'),
c('List.Perm.take_inter','∀ {α:Type u} [DecidableEq α] {l r:List α} (n:Nat),l.Perm r→r.Nodup→(l.take n).Perm (r.inter (l.take n))','α inst l r n h g','exact permLatticeSublistInterPA cert l r (l.take n) h g (List.take_sublist n l)'),
c('List.Perm.drop_inter','∀ {α:Type u} [DecidableEq α] {l r:List α} (n:Nat),l.Perm r→r.Nodup→(l.drop n).Perm (r.inter (l.drop n))','α inst l r n h g','exact permLatticeSublistInterPA cert l r (l.drop n) h g (permLatticeDropSubCF n l)'),
c('List.Perm.dropSlice_inter','∀ {α:Type u} [DecidableEq α] {l r:List α} (n m:Nat),l.Perm r→r.Nodup→(List.dropSlice n m l).Perm (r.inter (List.dropSlice n m l))','α inst l r n m h g','exact permLatticeSublistInterPA cert l r (List.dropSlice n m l) h g (permLatticeDropSliceSubCF n m l)')
]
await groupedCohort({stage:process.argv[2],taskId:'counterase_204a8d4b8f8dc99e',cohort:'list-perm-lattice',sharedReceipt:'list-perm-lattice-core',host,cases,description:'Native finite bag intersection permutation transport and equality, disjoint inter-append, and permutation-invariant selected take/drop/slice intersection with nodup. The published exact finite-count/erase PA table certificate provides occurrence counting, deletion and permutation reconstruction; normalized native sparse bag matcher preserved.'})
