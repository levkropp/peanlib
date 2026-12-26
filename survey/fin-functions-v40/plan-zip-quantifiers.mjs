import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-offdiag-index.json')[0],P='Peanlib.ListZipQuantifiers.',rows=[];
function add(name,binders,host,normalizedType){rows.push({...p,name:'List.'+name,binders,normalizedType,host:P+host,zipQuantifierSupport:true,normalizedOnly:true,rawFirst:false,polymorphic:true})}
const b='∀ {α:Type u} {l:List α} ',withK=b+'{n:Nat} {p:α×Nat→Prop}, ',zero=b+'{p:α×Nat→Prop}, ';
add('forall_mem_zipIdx',['α','l','n','p'],'allZip certificate l n p',withK+'(∀ x∈l.zipIdx n,p x)↔∀ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,n+i)');
add("forall_mem_zipIdx'",['α','l','p'],'allZipZero certificate l p',zero+'(∀ x∈l.zipIdx,p x)↔∀ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,i)');
add('exists_mem_zipIdx',['α','l','n','p'],'existsZip certificate l n p',withK+'(∃ x∈l.zipIdx n,p x)↔∃ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,n+i)');
add("exists_mem_zipIdx'",['α','l','p'],'existsZipZero certificate l p',zero+'(∃ x∈l.zipIdx,p x)↔∃ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,i)');
save('.work/fin-functions/plans-zip-quantifiers.json',pretty(rows));
