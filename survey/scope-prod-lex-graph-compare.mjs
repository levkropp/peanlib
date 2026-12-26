
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeProdLexGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeProdLex\n'
const c=(source,type,intro,proof)=>['prod_lex_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Prod.lex_iff','α β r s p q','exact lexIffPA certificate r s p q'),
c0('Prod.Lex.refl_left','α β r s inst p','exact lexReflLeftPA certificate r s p'),
c0('Prod.instReflLex_mathlib','α β r s inst','exact ⟨lexReflLeftPA certificate r s⟩'),
c0('Prod.Lex.refl_right','α β r s inst p','exact lexReflRightPA certificate r s p'),
c0('Prod.instReflLex_mathlib_1','α β r s inst','exact ⟨lexReflRightPA certificate r s⟩'),
c0('Prod.instIrreflLex_mathlib','α β r s inst1 inst2','exact lexIrreflPA certificate r s'),
c0('Prod.Lex.trans','α β r s inst1 inst2 p q t h g','exact lexTransPA certificate r s h g'),
c0('Prod.instIsTransLex','α β r s inst1 inst2','exact ⟨fun _ _ _=>lexTransPA certificate r s⟩'),
c0('Prod.instAntisymmLexOfIsStrictOrder','α β r s inst1 inst2','exact lexAntiPA certificate r s'),
c0('Prod.total_left','α β r s inst','exact lexTotalLeftPA certificate r s'),
c0('Prod.trichotomous','α β r s inst1 inst2','exact lexTrichotPA certificate r s'),
c0('Prod.instAsymmLex_mathlib','α β r s inst1 inst2','exact lexAsymmPA certificate r s')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-lex-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native product lex relation via PA two-case witness: strict first coordinate or second coordinate under equal first, finite tag bound exhaustiveness and case reconstruction. Full relation-class transport including transitivity, irrefl, antisymmetry, asymmetry and trichotomy.'})
