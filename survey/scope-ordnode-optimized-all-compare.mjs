import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const br=read('survey/finite-data/ordnode-size/receipt/Replay.lean'),bt=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeRotateHost','ScopeOrdnodeOptimized','ScopeOrdnodeFullBalancePA','ScopeOrdnodeFullBalance','ScopeOrdnodeErase','ScopeOrdnodeFullBalanceSides','ScopeOrdnodeOptimizedAll']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>{const s=read('survey/'+f+'.lean.inc');return f==='ScopeOrdnodeSizePA'?s.replace('type_of% Replay.exportedNegative',bt):s}).join('\n')+'\nopen Peanlib.OrdnodePA\n'
const cases=[
['ordnode_all_balanceL','Ordnode.all_balanceL','type_of% @Ordnode.all_balanceL','\n  intro α p l x r hl hr sl sr H\n  exact allBalanceLeftPA Replay.exportedNegative p l x r hl hr sl sr H'],
['ordnode_all_balanceR','Ordnode.all_balanceR','type_of% @Ordnode.all_balanceR','\n  intro α p l x r hl hr sl sr H\n  exact allBalanceRightPA Replay.exportedNegative p l x r hl hr sl sr H']
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_optimized_full_72157236bac8b014',cohort:'ordnode-optimized-all',sharedReceipt:'ordnode-optimized-full',host,cases,description:'Full native optimized Ordnode.balance equals simple checked balance for every sized balanced finite tree; PA node size and ratio arithmetic, impossible internal empty-child branches, cached singleton constraints and exact native rotation root reconstruction.'})
