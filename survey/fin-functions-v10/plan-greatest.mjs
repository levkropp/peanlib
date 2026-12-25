import {vars,v,s,lt,le,eq,neg,and,imp,impl,every,all,ex,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request,cases,absurd,witness} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe,notLt,conflict} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,n,k,i,j]=vars('a b n k i j')
const mark=k=>entry(a,b,k,1)
const before=(k,n)=>{const i=v('index');return every([i],impl(lt(k,i),le(i,n),neg(mark(i))))}
const max=(k,n)=>and(le(k,n),and(imp(neg(eq(k,0)),mark(k)),before(k,n)))
const existsMax=n=>{const k=v('maximum');return ex(k,max(k,n))}
const base=witness(0,both(refl(0),both(intro(absurd(mp(eq(0,0),'hyp','ring'))),gen(j,intros(3,conflict(0,j,'hyp','hyp'))))))
const yes=witness(s(n),both(refl(s(n)),both(intro('hyp'),gen(j,intros(3,conflict(s(n),j,'hyp','hyp'))))))
const no=obtain(k,max(k,n),'hyp',unpack([le(k,n),imp(neg(eq(k,0)),mark(k)),before(k,n)],'hyp',
  witness(k,both(trans(k,n,s(n),'hyp',use('le_succ',n)),both('hyp',
    gen(j,intros(2,cases(neg(mark(j)),eq(j,s(n)),intro(mp(mark(s(n)),'hyp',change(t=>mark(t),j,s(n),'hyp','hyp'))),
      invoke([i],[lt(k,i),le(i,n)],neg(mark(i)),[j],['hyp',unsucc(j,n,strict(j,s(n),'hyp','hyp'))])))))))))
lemma('finite_greatest_entry_exists',[a,b],[],all(n,existsMax(n)),induct(n,base,cases(existsMax(s(n)),mark(s(n)),yes,no)))
lemma('finite_greatest_entry_compare',[a,b,n,k,j],[before(k,n),le(j,n),mark(j)],le(j,k),
  notLt(k,j,intro(mp(mark(j),invoke([i],[lt(k,i),le(i,n)],neg(mark(i)),[j])))))
const req=request('finite_greatest_entry_exists'),req2=request('finite_greatest_entry_compare'),lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1],full=req[2],full2=req2[2]
const task=['pa',['and',app,['and',req[1],req2[1]]],'?'],proof=['library',[...new Map([...full[1],...full2[1]].filter(e=>!known.has(e[0])).map(e=>[e[0],e])).values()],['both',['use','beta_append'],['both',full[2],full2[2]]]]
const rows=[],ns='Peanlib.NatGreatest.',baseType='∀ {P:Nat→Prop} [DecidablePred P], ',G='Nat.findGreatest'
function addRow(name,binders,normalizedType,host){rows.push({name:'Nat.'+name,task,proof,ast:task[1],id:'natgreatest_'+sha(line(task)).slice(0,16),binders,normalizedType,host:ns+host,findSupport:true,greatestSupport:true,rawFirst:true})}
addRow('findGreatest_zero',['P','inst'],baseType+G+' P 0=0','zero certificate P')
addRow('findGreatest_succ',['P','inst','n'],baseType+'∀ n:Nat, '+G+' P (n+1)=if P (n+1) then n+1 else '+G+' P n','succ certificate P n')
addRow('findGreatest_eq',['P','inst','n','h'],baseType+'∀ {n}, P n→'+G+' P n=n','eq certificate P n h')
addRow('findGreatest_of_not',['P','inst','n','h'],baseType+'∀ {n}, ¬P (n+1)→'+G+' P (n+1)='+G+' P n','ofNot certificate P n h')
addRow('findGreatest_eq_iff',['m','k','P','inst'],baseType+'∀ {k m}, '+G+' P k=m ↔ m≤k ∧ (m≠0→P m) ∧ ∀ {n},m<n→n≤k→¬P n','eqIff certificate P k m')
addRow('findGreatest_eq_zero_iff',['k','P','inst'],baseType+'∀ {k}, '+G+' P k=0 ↔ ∀ {n},0<n→n≤k→¬P n','eqZeroIff certificate P k')
addRow('findGreatest_pos',['k','P','inst'],baseType+'∀ {k}, 0<'+G+' P k ↔ ∃ n,0<n ∧ n≤k ∧ P n','pos certificate P k')
addRow('findGreatest_spec',['m','P','inst','n','hmb','hm'],baseType+'∀ {n m}, m≤n→P m→P ('+G+' P n)','spec certificate P n m hmb hm')
addRow('findGreatest_le',['P','inst','n'],baseType+'∀ n, '+G+' P n≤n','le certificate P n')
addRow('le_findGreatest',['m','P','inst','n','hmb','hm'],baseType+'∀ {n m}, m≤n→P m→m≤'+G+' P n','leGreatest certificate P n m hmb hm')
addRow('findGreatest_mono_right',['P','inst','m','n','h'], '∀ (P:Nat→Prop) [DecidablePred P] {m n}, m≤n→'+G+' P m≤'+G+' P n','monoRight certificate P m n h')
addRow('findGreatest_mono_left',['P','Q','inst','inst2','h','n'], '∀ {P Q:Nat→Prop} [DecidablePred P] [DecidablePred Q], (∀ n,P n→Q n)→∀ n,'+G+' P n≤'+G+' Q n','monoLeft certificate P Q h n')
addRow('findGreatest_mono',['m','P','Q','inst','n','inst2','h','hm'], '∀ {P Q:Nat→Prop} [DecidablePred P] [DecidablePred Q], (∀ n,P n→Q n)→∀ {m n}, m≤n→'+G+' P m≤'+G+' Q n','mono certificate P Q h m n hm')
addRow('findGreatest_is_greatest',['k','P','inst','n','hk','hkb'],baseType+'∀ {n k}, '+G+' P n<k→k≤n→¬P k','greatest certificate P n k hk hkb')
addRow('findGreatest_of_ne_zero',['m','P','inst','n','h','h0'],baseType+'∀ {n m}, '+G+' P n=m→m≠0→P m','ofNeZero certificate P n m h h0')
save('.work/fin-functions/plans-greatest.json',JSON.stringify(rows));console.log('planned',rows.length)
