import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-nat-range-exact.json')[0];
save('.work/fin-functions/plans-nat-range-subperm.json',pretty([{...p,name:'Multiset.range_le',binders:['m','n'],normalizedType:'∀ {m n:Nat},(List.range m).Subperm (List.range n)↔m≤n',host:'Peanlib.NatRangeSubperm.subperm certificate m n',natRangeSubpermSupport:true}]))