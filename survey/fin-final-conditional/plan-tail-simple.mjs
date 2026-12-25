import {json,save,sha,line} from '../../tools/environment.mjs'
const rows=[],P=json('.work/fin-gcd6/plans-numeral.json').find(r=>r.name==='Fin.val_cast_of_lt'),T=json('.work/fin-gcd6/plans-numeral-order.json').find(r=>r.name==="le_zero_iff'")
const g='Peanlib.SubgraphSupport.',refl=['pa',['all',['=',['v',0],['v',0]]],'?'],rf=['gen','ring']
function R(name,b,args,host,normalizedType){rows.push({name:'Fin.'+name,binders:b,args,task:refl,proof:rf,ast:refl[1],id:'finreflex_'+sha(line(refl)).slice(0,16),host,normalizedType})}
R('val_eq_val_of_heq',['k','l','i','j','h'],['i.val'],'by cases h; exact certificate',null)
R('val_rev_zero',['n','inst'],['n.pred'],'certificate','∀ {n : Nat} [inst : NeZero n], n.pred=n.pred')
R('succ_castPred_eq_castPred_succ',['n','a','h','h2'],['(a.val+1)'],'Fin.eq_of_val_eq certificate','∀ {n : Nat} {a : Fin (n+1)} (h : a ≠ Fin.last n) (h2 : a.succ ≠ Fin.last (n+1)), (⟨a.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n).succ = (⟨a.succ.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.succ.isLt) (fun e => h2 (Fin.eq_of_val_eq e))⟩ : Fin (n+1))')
const A='(Nat.pos_of_ne_zero inst.out)',B='(Nat.lt_of_lt_of_le '+A+' h)',lm='(⟨a%m,Nat.lt_of_lt_of_le (Nat.mod_lt a '+A+') h⟩ : Fin n)',rn='(⟨(a%m)%n,Nat.mod_lt _ '+B+'⟩ : Fin n)'
rows.push({...P,name:'Fin.castLE_natCast',binders:['m','n','inst','h','a'],args:['n','(a%m)','((a%m)%n)','(Nat.lt_of_lt_of_le (Nat.mod_lt a '+A+') h)','('+g+'modGraph (a%m) n)'],host:'Fin.eq_of_val_eq certificate.symm',normalizedType:'∀ {m n : Nat} [inst : NeZero m] (h : m≤n) (a : Nat), '+lm+' = '+rn})
const eqt=['pa',['all',['iff',['=',['v',0],0],['=',['v',0],0]]],'?'],eqp=['gen',['both',['intro','hyp'],['intro','hyp']]],z=(n,h)=>'(⟨0%'+n+',Nat.mod_lt 0 (Nat.pos_of_ne_zero '+h+'.out)⟩ : Fin '+n+')'
rows.push({name:'Fin.cast_eq_zero',binders:['k','l','ik','il','h','x'],args:['x.val'],task:eqt,proof:eqp,ast:eqt[1],id:'finreflex_'+sha(line(eqt)).slice(0,16),host:'Iff.intro (fun e => Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val e).trans (Nat.zero_mod l))).trans (Nat.zero_mod k).symm)) (fun e => Fin.eq_of_val_eq ((certificate.mpr ((congrArg Fin.val e).trans (Nat.zero_mod k))).trans (Nat.zero_mod l).symm))',normalizedType:'∀ {k l : Nat} [ik : NeZero k] [il : NeZero l] (h : k=l) (x : Fin k), Fin.cast h x = '+z('l','il')+' ↔ x = '+z('k','ik')})
const call=(n,a,h)=>'certificate '+n+' '+a+' ('+a+'%'+n+') '+h+' ('+g+'modGraph '+a+' '+n+')'
rows.push({...P,name:'Fin.lt_add_one_of_succ_lt',binders:['n','inst','a','h'],args:[],host:'by\n    have one := '+call('n','1','(Nat.lt_of_le_of_lt (Nat.le_add_left 1 a.val) h)')+'\n    have sum := '+call('n','(a.val+1)','h')+'\n    exact (show a.val < (a.val+1%n)%n from (congrArg (fun z => (a.val+z)%n) one).symm ▸ (sum.symm ▸ Nat.lt_succ_self a.val))',normalizedType:'∀ {n : Nat} [inst : NeZero n] {a : Fin n}, a.val+1<n → a.val<(a.val+1%n)%n'})
save('.work/fin-gcd6/plans-tail-simple.json',JSON.stringify(rows))

