import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-fin-type-card-exact.json')[0],P='Peanlib.FinTypeCardExact.';
save('.work/fin-functions/plans-fin-filter-card.json',pretty([{...p,name:'Fin.card_filter_val_lt',binders:['n','m'],normalizedType:'∀ {n m:Nat}, ('+P+'prefixList m n).length=Nat.min n m',host:P+'filterCard certificate m n'}]));