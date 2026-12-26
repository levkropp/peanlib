import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0],rows=[];
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'List.'+name,binders,normalizedType,host:'Peanlib.ListProductShape.'+host,unitShapeSupport:true,eraseIndexSupport:true,productShapeSupport:true,rawFirst:!normalizedType,rawBoth:!!normalizedType,polymorphic:true})}
add('length_product',['α','β','l','r'],'productLength certificate l r','∀ {α:Type u} {β:Type v} (l:List α) (r:List β), (l.product r).length=l.length*r.length');
add("length_offDiag'",['α','l'],'offDiagLength certificate l');
add('length_offDiag',['α','l'],'offDiagSquare certificate l','∀ {α:Type u} (l:List α), l.offDiag.length=Nat.pow l.length 2-l.length');
add('length_tails',['α','l'],'tailsLength certificate l');
add('length_inits',['α','l'],'initsLength certificate l');
add('length_splitLengths',['α','l','sz'],'splitLength certificate l sz');
save('.work/fin-functions/plans-product-shape.json',pretty(rows));
