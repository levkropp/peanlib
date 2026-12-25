import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-natcount.json')[0],rows=[],ns='Peanlib.NatCountCard.'
function add(name,normalizedType,host){rows.push({...p,name:'Nat.'+name,binders:['p','inst','n'],normalizedType,host:ns+host,natCountCard:true,rawFirst:false,rawBoth:false})}
add('count_eq_card_filter_range','∀ (p:Nat→Prop) [DecidablePred p] (n:Nat), Nat.count p n=('+ns+'filtered p n).length','countFilter certificate p n')
add('count_eq_card_fintype','∀ (p:Nat→Prop) [DecidablePred p] (n:Nat), Nat.count p n=('+ns+'filteredSubtype p n).length','countSubtype certificate p n')
save('.work/fin-functions/plans-natcountcard.json',JSON.stringify(rows));console.log('planned',rows.length)
