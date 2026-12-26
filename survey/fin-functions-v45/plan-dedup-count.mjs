import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-nodup-count.json')[0],P='Peanlib.ListDedupCount.';
save('.work/fin-functions/plans-dedup-count.json',pretty([{...p,name:'List.count_dedup',binders:['α','d','l','a'],normalizedType:'∀ {α:Type u} [d:DecidableEq α] (l:List α) (a:α), l.dedup.count a=@ite Nat (a∈l) ('+P+'decMemCF a l) 1 0',host:P+'countDedup certificate l a',dedupCountSupport:true,normalizedOnly:true,rawFirst:false}]));
