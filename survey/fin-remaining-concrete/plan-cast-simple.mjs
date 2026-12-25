import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],not=a=>['not',a],iff=(a,b)=>['iff',a,b],imp=(a,b)=>['imp',a,b]
const x=V(0), rows=[]
function add(name,ast,binders,args,host,normalizedType){const task=['pa',['all',ast],'?'], proof=ast[0]==='iff'?['gen',['both',['intro','hyp'],['intro','hyp']]]:ast[0]==='imp'?['gen',['intro','hyp']]:linearScript(task[1]).proof;if(!proof)throw Error(name+' not proved');rows.push({name:'Fin.'+name,task,proof,ast:task[1],id:'castfin_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType})}
const refl=eq(x,x), ie=iff(eq(x,0),eq(x,0)), ine=imp(not(eq(x,0)),not(eq(x,0))), ip=iff(lt(0,x),lt(0,x)),val='Fin.eq_of_val_eq certificate'
const F='(⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))',f='(⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)'
const bound='Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))'
const cast='(⟨i.val, '+bound+'⟩ : Fin n)'
add('castLT_eq_castPred',refl,['n','i','h','h2'],['i.val'],val,'∀ {n : Nat} (i : Fin (n+1)) (h : i.val < n) (h2 : i ≠ Fin.last n), (⟨i.val,h⟩ : Fin n) = ⟨i.val,h⟩')
add('castPred_castSucc',refl,['n','i','h'],['i.val'],val,'∀ {n : Nat} {i : Fin n} (h : i.castSucc ≠ Fin.last n), (⟨i.val,i.isLt⟩ : Fin n) = i')
add('castPred_mk',refl,['n','i','h1','h2','h3'],['i'],val,'∀ {n : Nat} (i : Nat) (h1 : i < n) (h2 : i < n+1) (h3 : (⟨i,h2⟩ : Fin (n+1)) ≠ Fin.last n), (⟨i,h1⟩ : Fin n) = ⟨i,h1⟩')
add('castPred_eq_zero',ie,['n','inst','i','h'],['i.val'],'Iff.intro (fun e => Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val e).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm)) (fun e => Fin.eq_of_val_eq ((certificate.mpr ((congrArg Fin.val e).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm))','∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)} (h : i ≠ Fin.last n), '+cast+' = '+f+' ↔ i = '+F)
add('castPred_ne_zero',ine,['n','inst','i','h','hi'],['i.val'],'fun e => certificate (fun q => hi (Fin.eq_of_val_eq (q.trans (Nat.zero_mod _).symm))) ((congrArg Fin.val e).trans (Nat.zero_mod _))','∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)} (h : i ≠ Fin.last n), i ≠ '+F+' → '+cast+' ≠ '+f)
add('castSucc_pos_iff',ip,['n','inst','i'],['i.val'],'Iff.intro (fun h => (Nat.zero_mod n).symm ▸ certificate.mp ((Nat.zero_mod (n+1)) ▸ h)) (fun h => (Nat.zero_mod (n+1)).symm ▸ certificate.mpr ((Nat.zero_mod n) ▸ h))','∀ {n : Nat} [inst : NeZero n] {i : Fin n}, (0%(n+1)) < i.val ↔ (0%n) < i.val')
save('.work/fin-gcd6/plans-cast-simple.json',JSON.stringify(rows))

