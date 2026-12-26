import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=f=>read('survey/'+f+'.lean.inc')
const host='import Mathlib.Combinatorics.Quiver.Path.Vertices\nimport Replay\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option linter.auxLemma false\n'+['ScopeListSums','ScopeQuiverPathCert','ScopeQuiverPathCore'].map(inc).join('\n')+'\nopen Quiver Peanlib.QuiverPath\nuniverse u v\n'
const prefix='Quiver.Path.'
const c=(source,type,proof)=>['quiver_'+createHash('sha256').update(prefix+source).digest('hex').slice(0,16),prefix+source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const ctx='∀ {V:Type u} [Quiver.{v} V],'
const ab=ctx+'∀ {a b:V},'
const abc=ctx+'∀ {a b c:V},'
const same=ctx+'∀ {a:V},'
const comp=abc+'∀ {p1 p2:Path a b} {q1 q2:Path b c},'
const cases=[
 c('nil_ne_cons',ab+'∀ (p:Path a b) (e:b ⟶ a),Path.nil≠p.cons e','intro V Q a b p e\nexact nilNeCons Replay.exportedNegative p e'),
 c('cons_ne_nil',ab+'∀ (p:Path a b) (e:b ⟶ a),p.cons e≠Path.nil','intro V Q a b p e h\nexact nilNeCons Replay.exportedNegative p e h.symm'),
 c('eq_of_length_zero',ab+'∀ (p:Path a b),p.length=0→a=b','intro V Q a b p h\nexact zeroEndpoint Replay.exportedNegative p h'),
 c('eq_nil_of_length_zero',same+'∀ (p:Path a a),p.length=0→p=Path.nil','intro V Q a p h\nexact zeroNil Replay.exportedNegative p h'),
 c('length_comp',ab+'∀ (p:Path a b) {c:V} (q:Path b c),(p.comp q).length=p.length+q.length','intro V Q a b p c q\nexact lenComp Replay.exportedNegative p q'),
 c('comp_inj',comp+'q1.length=q2.length→(p1.comp q1=p2.comp q2↔p1=p2∧q1=q2)','intro V Q a b c p1 p2 q1 q2 h\nexact compInj Replay.exportedNegative h'),
 c("comp_inj'",comp+'p1.length=p2.length→(p1.comp q1=p2.comp q2↔p1=p2∧q1=q2)','intro V Q a b c p1 p2 q1 q2 h\nexact compInjLeftLen Replay.exportedNegative h'),
 c('comp_injective_left',abc+'∀ (q:Path b c),Function.Injective (fun p:Path a b=>p.comp q)','intro V Q a b c q\nexact compInjLeft Replay.exportedNegative q'),
 c('comp_injective_right',abc+'∀ (p:Path a b),Function.Injective (p.comp : Path b c→Path a c)','intro V Q a b c p\nexact compInjRight Replay.exportedNegative p'),
 c('comp_inj_left',abc+'∀ {p1 p2:Path a b} {q:Path b c},p1.comp q=p2.comp q↔p1=p2','intro V Q a b c p1 p2 q\nexact compInjLeftIff Replay.exportedNegative'),
 c('comp_inj_right',abc+'∀ {p:Path a b} {q1 q2:Path b c},p.comp q1=p.comp q2↔q1=q2','intro V Q a b c p q1 q2\nexact compInjRightIff Replay.exportedNegative'),
 c('eq_toPath_comp_of_length_eq_succ',ab+'∀ (p:Path a b) {n:Nat},p.length=n+1→∃ (c:V) (e:a ⟶ c) (q:Path c b) (_:q.length=n),p=e.toPath.comp q','intro V Q a b p n h\nexact decomposeFirst Replay.exportedNegative p h'),
 c('length_ne_zero_iff_eq_comp',ab+'∀ (p:Path a b),p.length≠0↔∃ (c:V) (e:a ⟶ c) (q:Path c b),p=e.toPath.comp q∧p.length=q.length+1','intro V Q a b p\nexact nonzeroFirst Replay.exportedNegative p'),
 c('length_ne_zero_iff_eq_cons',ab+'∀ (p:Path a b),p.length≠0↔∃ (c:V) (q:Path a c) (e:c ⟶ b),p=q.cons e','intro V Q a b p\nexact nonzeroLast Replay.exportedNegative p'),
 c('exists_eq_comp_of_le_length',ab+'∀ (p:Path a b) {n:Nat},n≤p.length→∃ (d:V) (p1:Path a d) (p2:Path d b),p=p1.comp p2∧p1.length=n','intro V Q a b p n h\nexact splitPath Replay.exportedNegative p h'),
 c('length_eq_zero_iff',same+'∀ (p:Path a a),p.length=0↔p=Path.nil','intro V Q a p\nexact nilIff Replay.exportedNegative p'),
 c('nil_of_comp_eq_nil_left',ab+'∀ {p:Path a b} {q:Path b a},p.comp q=Path.nil→p.length=0','intro V Q a b p q h\nexact (compNilZero Replay.exportedNegative h).1'),
 c('nil_of_comp_eq_nil_right',ab+'∀ {p:Path a b} {q:Path b a},p.comp q=Path.nil→q.length=0','intro V Q a b p q h\nexact (compNilZero Replay.exportedNegative h).2'),
 c('comp_eq_nil_iff',ab+'∀ {p:Path a b} {q:Path b a},p.comp q=Path.nil↔p.length=0∧q.length=0','intro V Q a b p q\nexact compNilIff Replay.exportedNegative')
]
await groupedCohort({stage:process.argv[2],taskId:'quiver_path_da142f24f0ce0aa5',cohort:'quiver-path-core',host,cases,description:'PA path length composition recurrence, successor discrimination, zero-sum decomposition, additive cancellation, predecessor witnesses and complete bounded cut successor partition. Native dependent Path traversal implements exact finite edge decomposition and concatenation recovery using these arithmetic rules with all vertices/edges/quiver universes retained.'})
