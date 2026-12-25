import {json,save,sha,line} from '../../tools/environment.mjs'
const rows=[],P=json('.work/fin-gcd6/plans-numeral.json').find(r=>r.name==='Fin.val_cast_of_lt'),T=json('.work/fin-gcd6/plans-numeral.json').find(r=>r.name==="val_one'")
const g='Peanlib.SubgraphSupport.',pos='(Nat.pos_of_ne_zero inst.out)',pos1='(Nat.zero_lt_succ n)',pos2='(Nat.zero_lt_succ (n+1))',one1='(Nat.succ_lt_succ '+pos+')',one2='(Nat.succ_lt_succ (Nat.zero_lt_succ n))',two2='(Nat.succ_lt_succ '+one1+')'
const Z=(a,n,p)=>'(⟨'+a+'%'+n+',Nat.mod_lt '+a+' '+p+'⟩ : Fin '+n+')'
const z0=Z('0','n',pos),z1=Z('0','(n+1)',pos1),o1=Z('1','(n+1)',pos1),o2=Z('1','(n+2)',pos2),t2=Z('2','(n+2)',pos2)
const hd='∀ {n : Nat} [inst : NeZero n], ',call=(n,a,h)=>'certificate '+n+' '+a+' ('+a+'%'+n+') '+h+' ('+g+'modGraph '+a+' '+n+')'
const add=(name,ty,host,args=[],extra={})=>rows.push({...P,name:'Fin.'+name,binders:['n','inst'],args,host,normalizedType:hd+ty,...extra})
add("succ_zero_eq_one'",z0+'.succ = '+o1,'Fin.eq_of_val_eq ((congrArg Nat.succ (Nat.zero_mod n)).trans ('+call('(n+1)','1',one1)+').symm)')
add("succ_one_eq_two'",o1+'.succ = '+t2,'Fin.eq_of_val_eq ((congrArg Nat.succ ('+call('(n+1)','1',one1)+')).trans ('+call('(n+2)','2',two2)+').symm)')
add('one_lt_last','1%(n+2)<n+1','show 1%(n+2)<n+1 from ('+call('(n+2)','1',one2)+').symm ▸ '+one1)
const cz='(⟨0%(n+1),((Nat.zero_mod (n+1)).symm ▸ '+pos+')⟩ : Fin n)'
add('castPred_zero',cz+' = '+z0,'Fin.eq_of_val_eq (('+call('(n+1)','0',pos1)+').trans ('+call('n','0',pos)+').symm)')
add("castSucc_zero'",z0+'.castSucc = '+z1,'Fin.eq_of_val_eq (('+call('n','0',pos)+').trans ('+call('(n+1)','0',pos1)+').symm)')
const me='(Peanlib.Compare.splitUnique (Nat.mod_lt 1 '+pos2+') '+one2+' (('+g+'splitNat '+pos2+' 1).trans ((Nat.zero_add 1).symm.trans (congrArg (·+1) (Nat.mul_zero (n+2)).symm))))'; const co='(⟨1%(n+2),('+me+'.2).symm ▸ '+one1+'⟩ : Fin (n+1))'
add('castPred_one',co+' = '+o1,'Fin.eq_of_val_eq (('+call('(n+2)','1',one2)+').trans ('+call('(n+1)','1',one1)+').symm)')
const hpos='(Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))',cp='(Peanlib.FinAboveSupport.predClean '+o1+' '+hpos+')'
// The PA mod-small certificate gives 1 as the input; the separately checked
// predecessor graph is applied to obtain value zero without using source proof.
add("pred_one'",'∀ (h : '+o1+' ≠ '+z1+'), '+cp+' = '+z0,'Fin.eq_of_val_eq ((Nat.succ.inj ((Peanlib.FinAboveSupport.predCleanGraph '+o1+' '+hpos+').trans ('+call('(n+1)','1',one1)+'))).trans (Nat.zero_mod n).symm)',[],{binders:['n','inst','h'],predSupport:true})
save('.work/fin-gcd6/plans-num-cast.json',JSON.stringify(rows))

