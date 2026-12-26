import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const br=read('survey/finite-data/ordnode-size/receipt/Replay.lean'),bt=br.slice(br.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const inc=['ScopeBinaryEncodingDivBase','ScopeOrdnodeSizePA','ScopeOrdnodeSizeHost','ScopeOrdnodeRotateHost','ScopeOrdnodeOptimized','ScopeOrdnodeFullBalancePA','ScopeOrdnodeFullBalance','ScopeOrdnodeErase','ScopeOrdnodeFullBalanceSides']
const host='import Mathlib.Data.Ordmap.Invariants\nimport Replay\n'+inc.map(f=>{const s=read('survey/'+f+'.lean.inc');return f==='ScopeOrdnodeSizePA'?s.replace('type_of% Replay.exportedNegative',bt):s}).join('\n')+'\nopen Peanlib.OrdnodePA\n'
const cases=[
['ordnode_balance_left_eq','Ordnode.balanceL_eq_balance','type_of% @Ordnode.balanceL_eq_balance','\n  intro α l x r sl sr H1 H2\n  exact balanceLEqPA Replay.exportedNegative l x r sl sr H1 H2'],
['ordnode_balance_left_prime',"Ordnode.balanceL_eq_balance'","type_of% @Ordnode.balanceL_eq_balance'",'\n  intro α l x r hl hr sl sr H\n  exact balanceLeftPrimePA Replay.exportedNegative l x r hl hr sl sr H'],
['ordnode_balance_right_prime',"Ordnode.balanceR_eq_balance'","type_of% @Ordnode.balanceR_eq_balance'",'\n  intro α l x r hl hr sl sr H\n  exact balanceRightPrimePA Replay.exportedNegative l x r hl hr sl sr H'],
['ordnode_size_balanceL','Ordnode.size_balanceL','type_of% @Ordnode.size_balanceL','\n  intro α l x r hl hr sl sr H\n  exact sizeBalanceLeftPA Replay.exportedNegative l x r hl hr sl sr H'],
['ordnode_size_balanceR','Ordnode.size_balanceR','type_of% @Ordnode.size_balanceR','\n  intro α l x r hl hr sl sr H\n  exact sizeBalanceRightPA Replay.exportedNegative l x r hl hr sl sr H']
]
await groupedCohort({stage:process.argv[2],taskId:'ordnode_optimized_full_72157236bac8b014',cohort:'ordnode-optimized-sides',sharedReceipt:'ordnode-optimized-full',host,cases,description:'Full native optimized Ordnode.balance equals simple checked balance for every sized balanced finite tree; PA node size and ratio arithmetic, impossible internal empty-child branches, cached singleton constraints and exact native rotation root reconstruction.'})
