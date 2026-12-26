import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const lib=json('pa.json'), app=lib.find(e=>e[0]==='beta_append')[1], uniq=lib.find(e=>e[0]==='power_unique')[1];
const task=['pa',['and',app,uniq],'?'],proof=['both',['use','beta_append'],['use','power_unique']];
const rows=[{name:'List.length_sublists',task,proof,ast:task[1],id:'listpow_'+sha(line(task)).slice(0,16),binders:['α','l'],normalizedType:'∀ {α:Type u} (l:List α), l.sublists.length=Nat.pow 2 l.length',host:'Peanlib.ListPowerShape.sublistsLength certificate l',powerShapeSupport:true,rawBoth:true,polymorphic:true}];
save('.work/fin-functions/plans-power-shape.json',pretty(rows));
