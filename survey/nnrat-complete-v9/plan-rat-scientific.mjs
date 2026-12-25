import {json,save,sha,line} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-rat-power.json')[0],pa=json('pa.json'),total=pa.find(x=>x[0]==='power_total'),pos=pa.find(x=>x[0]==='power_pos'),task=['pa',['and',total[1],pos[1]],'?'],proof=['both',['use','power_total'],['use','power_pos']],R='Peanlib.RatCoreBridge.',S='Peanlib.RatScientificSupport.',sci='('+S+'rsci Replay.exportedNegative m s e)',rows=[]
function add(name,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratsci_'+sha(line(task)).slice(0,16),ratProductSupport:true,ratAddSupport:true,ratDivisionSupport:true,ratDivisionExtra:true,ratSciSupport:true,binders:['m','s','e'],args:[],normalizedType:ty,host})}
add('ofScientific_nonneg','\u2200 (m : Nat) (s : Bool) (e : Nat), '+R+'rle '+R+'rzero '+sci,S+'sciNonneg certificate m s e')
add('ofScientific_eq_ofScientific','\u2200 (m : Nat) (s : Bool) (e : Nat), '+sci+'='+sci,S+'sciEq certificate m s e')
save('.work/nnrat-complete/plans-rat-scientific.json',JSON.stringify(rows))
