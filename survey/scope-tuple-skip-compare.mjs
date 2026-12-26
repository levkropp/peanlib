import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const support='survey/fin-functions-v27/evidence/tupleidx_6c9eedff087e17f4/'
const mods=['FinTableBase','FinTupleIndex','FinTupleInsert']
const prepared=mods.map(f=>read(support+f+'.lean').replace(/^import .*$/gm,'').replace(/^#print axioms .*$/gm,'').replace(/^([ \t]*)IO\.println "kernel[^"\n]*"$/gm,'$1pure ()').replaceAll('→',' → ').replaceAll('↔',' ↔ ').replaceAll('∧',' ∧ ').replaceAll('∨',' ∨ ').replaceAll('∀','∀ ').replaceAll('∃','∃ ').replaceAll('≤',' ≤ ').replace(/<(?=[A-Za-z0-9_])/g,' < '))
const host='import Mathlib.Data.Fin.Tuple.Basic\nimport Replay\nset_option linter.unusedVariables false\n'+prepared.join('\n')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeTupleSkip.lean.inc')+'\nuniverse u v\nopen Peanlib.TupleSkip Peanlib.FinTupleCons\n'
const c=(source,type,proof)=>['tuple_skip_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {n:Nat} {A:Fin (n+1)→Sort u}'
const cases=[
c('Fin.insertNth_apply_same',T+' (i:Fin (n+1)) (x:A i) (p:∀ j:Fin n,A (i.succAbove j)),Peanlib.FinTupleInsert.insertCF i x p i=x',`intro n A i x p
exact insertSamePA ${R} i x p`),
c('Fin.insertNth_left_injective',T+' {p:Fin (n+1)} (x:∀ i:Fin n,A (p.succAbove i)),Function.Injective (fun y:A p=>Peanlib.FinTupleInsert.insertCF p y x)',`intro n A p x
exact insertLeftInjPA ${R} x`),
c('Fin.removeNth_apply',T+` (p:Fin (n+1)) (f:∀ i,A i) (i:Fin n),removeCF ${R} p f i=f (p.succAbove i)`,`intro n A p f i
exact removeApplyPA ${R} p f i`),
c('Fin.removeNth_zero',T+` (f:∀ i,A i),removeCF ${R} (zeroAt n) f=tailCF ${R} f`,`intro n A f
exact removeZeroPA ${R} f`),
c('Fin.removeNth_fun_const',`∀ {A:Type u} {n:Nat} (i:Fin (n+1)) (a:A),removeCF ${R} (A:=fun _=>A) i (fun _=>a)=(fun _=>a)`,`intro A n i a
exact removeConstPA ${R} i a`),
c('Fin.tail_def',T+` {q:∀ i,A i},tailCF ${R} (fun k=>q k)=(fun k:Fin n=>q k.succ)`,`intro n A q
exact tailDefPA ${R}`),
c('Fin.tail_cons',T+` (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),tailCF ${R} (consCF x p)=p`,`intro n A x p
exact tailConsPA ${R} x p`),
c('Fin.cons_comp_succ',`∀ {n:Nat} {A:Sort u} (x:A) (p:Fin n→A),consCF (α:=fun _=>A) x p ∘ succCF ${R}=p`,`intro n A x p
exact consCompPA ${R} x p`),
c('Fin.consCases_cons',T+` {M:(∀ i,A i)→Sort v} (step:∀ (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),M (consCF x p)) (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),step (consCF x p (zeroAt n)) (tailCF ${R} (consCF x p))=step x p`,`intro n A M step x p
exact consCasesComputePA ${R} step x p`)
]
await groupedCohort({stage:process.argv[2],taskId:'tuple_skip_b864f37058a3262f',cohort:'tuple-skip',host,cases,description:'Actual native dependent finite tuple insertion/removal and tail/cons computation via checked PA selector uniqueness and skip-index arithmetic (successor inclusion, bounds, functional branch graph and zero skip). Native finite dependent transport and judgmental function reduction preserve full original Sort-polymorphic motives; no function extensionality.'})
