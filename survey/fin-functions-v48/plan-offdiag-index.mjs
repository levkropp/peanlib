import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-permaux-index.json')[0],P='Peanlib.ListOffDiagIndex.',rows=[];
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'List.'+name,binders,normalizedType,host:P+host,permAuxIndexSupport:false,offDiagIndexSupport:true,normalizedOnly:!!normalizedType,rawFirst:!normalizedType,polymorphic:true})}
const ty='∀ {α:Type u} {l:List α} {x:α×α}, x∈l.offDiag↔∃ (i:Nat) (hi:i<l.length) (j:Nat) (hj:j<l.length), i≠j ∧ l.get ⟨i,hi⟩=x.fst ∧ l.get ⟨j,hj⟩=x.snd';
add('mem_offDiag_iff_getElem',['α','l','x'],'offDiagNat certificate l x',ty);
add('Nodup.mem_offDiag',['α','l','h','x'],'nodupOffDiagMem certificate l h x');
save('.work/fin-functions/plans-offdiag-index.json',pretty(rows));
