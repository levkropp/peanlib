import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-slice-shape.json')[0],rows=[],P='Peanlib.ListSplitCount.',base='∀ {α:Type u} (l:List α) (sz:List Nat)';
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'List.'+name,binders,normalizedType,host:P+host,splitCountSupport:true,rawFirst:!normalizedType,rawBoth:!!normalizedType,polymorphic:true})}
add('length_splitLengths_getElem_le',['α','l','sz','i','hi'],'getBound certificate l sz i hi',base+" {i:Nat} {hi:i<(sz.splitLengths l).length}, ((sz.splitLengths l)[i]).length≤sz[i]'("+P+'chunkIndex l sz i hi)');
add('length_mem_splitLengths',['α','l','sz','b','h','s','hs'],'memberBound certificate l sz b h s hs');
add('map_splitLengths_length',['α','l','sz','h'],'mapExact certificate l sz h',base+', '+P+'sumCF sz≤l.length→(sz.splitLengths l).map List.length=sz');
add('splitLengths_length_getElem',['α','l','sz','h','i','hi'],'getAllExact certificate l sz h i hi',base+' ('+'h:'+P+'sumCF sz≤l.length) (i:Nat) (hi:i<(sz.splitLengths l).length), ((sz.splitLengths l)[i]).length=sz[i]\'( '+P+'chunkIndex l sz i hi)');
add('length_splitLengths_getElem_eq',['α','l','sz','i','hi','h'],'getPrefixExact certificate l sz i hi h',base+' {i:Nat} (hi:i<sz.length), '+P+'sumCF (sz.take (i+1))≤l.length→((sz.splitLengths l)[i]\'('+P+'indexChunk l sz i hi)).length=sz[i]');
add('flatten_splitLengths',['α','l','sz','h'],'flattenExact certificate l sz h',base+', l.length≤'+P+'sumCF sz→(sz.splitLengths l).flatten=l');
save('.work/fin-functions/plans-split-count.json',pretty(rows));
