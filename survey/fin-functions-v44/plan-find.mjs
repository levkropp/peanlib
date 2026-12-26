import {vars,s,eq,lt,le,neg,and,gens,intro,lemma,use,invoke,request,mp,ex,gen,obtain,unpack,both,witness,apply,induct,cases,absurd,have,sym} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {notLt,zero,conflict,strict,ltLe,unsucc,change} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
import {every,imp} from '../../tools/calculus.mjs'
const [a,b,k,j,i]=vars('a b k j i')
const before=every([i],imp(lt(i,k),neg(entry(a,b,i,1))))
lemma('fin_least_entry_le',[a,b,k,j],[before,entry(a,b,j,1)],le(k,j),
  notLt(j,k,intro(mp(entry(a,b,j,1),invoke([i],[lt(i,k)],neg(entry(a,b,i,1)),[j])))))
const n=vars('n')[0],t=vars('t')[0],z=vars('z')[0]
const hit=i=>entry(a,b,i,1)
const has=(q)=>{ const r=vars('r')[0]; return ex(r,and(lt(r,q),hit(r))) }
const earlier=k=>{ const r=vars('r')[0]; return every([r],imp(lt(r,k),neg(hit(r)))) }
const least=(k,q)=>and(lt(k,q),and(hit(k),earlier(k)))
const out=q=>{ const r=vars('r')[0]; return ex(r,least(r,q)) }
const beforeN=gen(j,intro(intro(mp(has(n),'hyp',witness(j,both('hyp','hyp'))))))
const widen=obtain(k,least(k,n),mp(has(n),'hyp'),unpack([lt(k,n),hit(k),earlier(k)],'hyp',
  witness(k,both(ltLe(k,n,s(n),'hyp',use('le_succ',n)),both('hyp','hyp')))))
const latest=obtain(i,and(lt(i,s(n)),hit(i)),'hyp',unpack([lt(i,s(n)),hit(i)],'hyp',
  cases(out(s(n)),eq(i,n),
    witness(n,both(use('le_refl',s(n)),both(change(q=>hit(q),i,n,'hyp','hyp'),beforeN))),
    absurd(mp(has(n),'hyp',witness(i,both(strict(i,n,unsucc(i,n,'hyp'),'hyp'),'hyp')))))))
const minBase=intro(obtain(i,and(lt(i,0),hit(i)),'hyp',unpack([lt(i,0),hit(i)],'hyp',absurd(conflict(i,0,'hyp',zero(i))))))
const minStep=intro(cases(out(s(n)),has(n),widen,latest))
lemma('fin_minimum_entry',[a,b],[],every([n],imp(has(n),out(n))),induct(n,minBase,minStep))
const minreq=request('fin_minimum_entry')
const req=request('fin_least_entry_le'),lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),f=lib.find(e=>e[0]==='beta_append')[1],full=req[2]
const task=['pa',['and',f,['and',req[1],minreq[1]]],'?'],proof=['library',[...new Map([...full[1],...minreq[2][1]].filter(e=>!known.has(e[0])).map(e=>[e[0],e])).values()],['both',['use','beta_append'],['both',full[2],minreq[2][2]]]]
const rows=[],ns='Peanlib.FinPredicate.'
function add(name,binders,normalizedType,host){rows.push({name:'Fin.'+name,task,proof,ast:task[1],id:'finfind_'+sha(line(task)).slice(0,16),binders,normalizedType,host:ns+host,findSupport:true})}
const base='∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∃ k, p k), '
add('find_spec',['n','p','inst','h'],base+'p (Peanlib.FinFindClean.find p h)','spec certificate p h')
add('find_min',['n','p','inst','h','j','hj'],base+'∀ {j : Fin n}, j<Peanlib.FinFindClean.find p h → ¬p j','min certificate p h j hj')
add('find_le_of_pos',['n','p','inst','h','j','hj'],base+'∀ {j : Fin n}, p j → Peanlib.FinFindClean.find p h ≤ j','leOfPos certificate p h j hj')
add('find_eq_iff',['n','p','inst','i','h'],'∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] {i : Fin n} (h : ∃ k, p k), Peanlib.FinFindClean.find p h=i ↔ p i ∧ ∀ j<i, ¬p j','eqIff certificate p h i')
add('find_lt_iff',['n','p','inst','h','i'],base+'∀ i : Fin n, Peanlib.FinFindClean.find p h<i ↔ ∃ m<i, p m','ltIff certificate p h i')
add('find_le_iff',['n','p','inst','h','i'],base+'∀ i : Fin n, Peanlib.FinFindClean.find p h≤i ↔ ∃ m≤i, p m','leIff certificate p h i')
add('lt_find_iff',['n','p','inst','h','i'],base+'∀ i : Fin n, i<Peanlib.FinFindClean.find p h ↔ ∀ m≤i, ¬p m','ltFindIff certificate p h i')
add('le_find_iff',['n','p','inst','h','i'],base+'∀ i : Fin n, i≤Peanlib.FinFindClean.find p h ↔ ∀ m<i, ¬p m','leFindIff certificate p h i')
const succ='∀ {n:Nat} {p:Fin (n+1)→Prop} [DecidablePred p] (h:∃k,p k), '
add('find_eq_zero',['n','p','inst','h'],succ+'Peanlib.FinFindClean.find p h=⟨0,Nat.succ_pos n⟩ ↔ p ⟨0,Nat.succ_pos n⟩','eqZero certificate p h')
add('find_pos',['n','p','inst','h'],succ+'(⟨0,Nat.succ_pos n⟩ : Fin (n+1))<Peanlib.FinFindClean.find p h ↔ ¬p ⟨0,Nat.succ_pos n⟩','pos certificate p h')
const du='∀ {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q], '
add('find_le',['n','p','inst','i','hi'],'∀ {n : Nat} {p : Fin n → Prop} [DecidablePred p] {i : Fin n} (hi : p i), Peanlib.FinFindClean.find p ⟨i,hi⟩ ≤ i','leOfPos certificate p ⟨i,hi⟩ i hi')
add('find_mono_of_le',['n','p','q','inst','inst2','i','hi','hpq'],du+'∀ {i : Fin n} (hi : q i) (hpq : ∀ j≤i, q j→p j), Peanlib.FinFindClean.find p ⟨i,hpq i (Nat.le_refl _) hi⟩≤Peanlib.FinFindClean.find q ⟨i,hi⟩','monoLe certificate p q i hi hpq')
add('find_mono',['n','p','q','inst','inst2','h','hp','hq'],du+'(∀ i, q i→p i) → ∀ {hp:∃i,p i} {hq:∃i,q i}, Peanlib.FinFindClean.find p hp≤Peanlib.FinFindClean.find q hq','mono certificate p q h hp hq')
add('find_congr',['n','p','q','inst','inst2','i','hi','hpq'],du+'∀ {i:Fin n} (hi:p i) (hpq:∀ j≤i, p j↔q j), Peanlib.FinFindClean.find p ⟨i,hi⟩=Peanlib.FinFindClean.find q ⟨i,(hpq i (Nat.le_refl _)).mp hi⟩','congrLe certificate p q i hi hpq')
add("find_congr'",['n','p','q','inst','inst2','hp','hq','h'],du+'∀ {hp:∃i,p i} {hq:∃i,q i}, (∀ {i}, p i↔q i) → Peanlib.FinFindClean.find p hp=Peanlib.FinFindClean.find q hq','congrAll certificate p q hp hq h')
save('.work/fin-functions/plans-find.json',JSON.stringify(rows));console.log('planned',rows.length)
