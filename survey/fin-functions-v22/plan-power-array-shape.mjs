import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-power-shape.json')[0];
save('.work/fin-functions/plans-power-array-shape.json',pretty([{...p,name:"List.length_sublists'",normalizedType:"∀ {α:Type u} (l:List α), l.sublists'.length=Nat.pow 2 l.length",host:'Peanlib.ListPowerArrayShape.sublistsPrimeLength certificate l',powerArraySupport:true}]));
