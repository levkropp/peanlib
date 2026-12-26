
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeSigmaLexGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Sigma.Lex\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeSigmaLex\n'
const c=(source,type,intro,proof)=>['sigma_lex_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Sigma.lex_iff','α β r s p q','exact lexIffPA certificate r s p q'),
c0('Sigma.Lex.mono','α β r1 r2 s1 s2 hr hs p q h',`have h:=rebuilt certificate h
cases h with
| left a b k=>exact .left a b (hr _ _ k)
| right a b k=>exact .right a b (hs _ _ _ k)`),
c0('Sigma.Lex.mono_left','α β r1 r2 s hr p q h',`have h:=rebuilt certificate h
cases h with
| left a b k=>exact .left a b (hr _ _ k)
| right a b k=>exact .right a b k`),
c0('Sigma.Lex.mono_right','α β r s1 s2 hs p q h',`have h:=rebuilt certificate h
cases h with
| left a b k=>exact .left a b k
| right a b k=>exact .right a b (hs _ _ _ k)`),
c0('Sigma.lex_swap','α β r s p q',`constructor <;> intro h <;> have h:=rebuilt certificate h <;> cases h with
| left a b k=>exact .left b a k
| right a b k=>exact .right b a k`),
c0('Sigma.instReflLex','α β r s inst',`constructor
intro p
apply (lexIffPA certificate r s p p).mpr
exact Or.inr ⟨rfl,Std.Refl.refl _⟩`),
c0('Sigma.instIrreflLex','α β r s ir is',`constructor
intro p h
cases (lexIffPA certificate r s p p).mp h with
| inl h=>exact Std.Irrefl.irrefl _ h
| inr h=>exact Std.Irrefl.irrefl _ h.2`),
c0('Sigma.instIsTransLex','α β r s ir is',`constructor
intro p q t h g
have h:=rebuilt certificate h
have g:=rebuilt certificate g
cases h <;> cases g
· exact .left _ _ (IsTrans.trans _ _ _ ‹_› ‹_›)
· exact .left _ _ ‹_›
· exact .left _ _ ‹_›
· exact .right _ _ (IsTrans.trans _ _ _ ‹_› ‹_›)`),
c0('Sigma.instSymmLex','α β r s ir is',`constructor
intro p q h
have h:=rebuilt certificate h
cases h with
| left a b k=>exact .left b a (Std.Symm.symm _ _ k)
| right a b k=>exact .right b a (Std.Symm.symm _ _ k)`),
c0('Sigma.instAntisymmLexOfAsymm','α β r s ir is',`constructor
intro p q h g
have h:=rebuilt certificate h
have g:=rebuilt certificate g
cases h <;> cases g
· exact False.elim (@Std.Asymm.asymm α r ir _ _ ‹_› ‹_›)
· exact False.elim (@Std.Asymm.asymm α r ir _ _ ‹_› ‹_›)
· exact False.elim (@Std.Asymm.asymm α r ir _ _ ‹_› ‹_›)
· exact congrArg (Sigma.mk _) (Std.Antisymm.antisymm _ _ ‹_› ‹_›)`),
c0('Sigma.instTrichotomousLex','α β r s ir is',`constructor
intro p q h g
have e:p.1=q.1:=Std.Trichotomous.trichotomous p.1 q.1
  (fun k=>h ((lexIffPA certificate r s p q).mpr (Or.inl k)))
  (fun k=>g ((lexIffPA certificate r s q p).mpr (Or.inl k)))
cases p with
| mk i a=>
  cases q with
  | mk j b=>
    change i=j at e
    subst j
    have ab:a=b:=Std.Trichotomous.trichotomous a b
      (fun k=>h ((lexIffPA certificate r s _ _).mpr (Or.inr ⟨rfl,k⟩)))
      (fun k=>g ((lexIffPA certificate r s _ _).mpr (Or.inr ⟨rfl,k⟩)))
    exact congrArg (Sigma.mk i) ab`),
c0('PSigma.lex_iff','α β r s p q','exact pLexIffPA certificate r s p q'),
c0('PSigma.Lex.mono','α β r1 r2 s1 s2 hr hs p q h',`have h:=pRebuilt certificate h
cases h with
| left a b k=>exact .left a b (hr _ _ k)
| right i k=>exact .right i (hs _ _ _ k)`),
c0('PSigma.Lex.mono_left','α β r1 r2 s hr p q h',`have h:=pRebuilt certificate h
cases h with
| left a b k=>exact .left a b (hr _ _ k)
| right i k=>exact .right i k`),
c0('PSigma.Lex.mono_right','α β r s1 s2 hs p q h',`have h:=pRebuilt certificate h
cases h with
| left a b k=>exact .left a b k
| right i k=>exact .right i (hs _ _ _ k)`)
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sigma-lex-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native dependent Sigma and PSigma lexicographic relations via PA two-case code and dependent equality transport: monotonicity, class relations and finite branch reconstruction.'})
