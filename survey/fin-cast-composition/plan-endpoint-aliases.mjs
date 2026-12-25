import {json,save} from '../../tools/environment.mjs'
const plans=json('.work/fin-gcd6/plans-endpoints.json'),L=plans.find(p=>p.name==='Fin.succAbove_eq_last_iff'),Z=plans.find(p=>p.name==='Fin.succAbove_eq_zero_iff')
const subst=(p,i)=>p.args.map(s=>s.replace(/\bi\b/g,i))
const F='(⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))',f='(⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)'
const rows=[
 {...L,name:'Fin.succAbove_ne_last',binders:[...L.binders,'hi'],host:'fun ha => hi (Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val ha)))'},
 {...L,name:'Fin.succAbove_ne_last_last',binders:['n','p','h'],args:subst(L,'(Fin.last n)'),host:'Fin.eq_of_val_eq (certificate.mpr rfl)'},
 {...Z,name:'Fin.succAbove_ne_zero',binders:[...Z.binders,'hi'],host:'fun ha => hi (Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val ha).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm))',normalizedType:'∀ {n : Nat} [inst : NeZero n] {p : Fin (n+1)} {i : Fin n}, p ≠ '+F+' → i ≠ '+f+' → p.succAbove i ≠ '+F},
 {...Z,name:'Fin.succAbove_ne_zero_zero',binders:['n','inst','p','h'],args:subst(Z,f),host:'Fin.eq_of_val_eq ((certificate.mpr (Nat.zero_mod n)).trans (Nat.zero_mod _).symm)',normalizedType:'∀ {n : Nat} [inst : NeZero n] {p : Fin (n+1)}, p ≠ '+F+' → p.succAbove '+f+' = '+F}
]
save('.work/fin-gcd6/plans-endpoint-aliases.json',JSON.stringify(rows))
