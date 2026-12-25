import {json,save} from '../../tools/environment.mjs'
const read=(f,n)=>json('.work/fin-gcd6/'+f+'.json').find(x=>x.name===n)
const rev={...read('plans-first','Fin.rev_involutive'),name:'Fin.rev_surjective',host:'⟨x1.rev, Fin.eq_of_val_eq certificate⟩',normalizedType:'∀ {x0 : Nat} (x1 : Fin x0), ∃ y : Fin x0, y.rev = x1'}
const pred={...read('plans-composition-compact','Fin.predAbove_succAbove'),name:'Fin.predAbove_surjective',host:'⟨p.castSucc.succAbove i, Fin.eq_of_val_eq certificate⟩',normalizedType:'∀ {n : Nat} (p : Fin n) (i : Fin n), ∃ j : Fin (n+1), Peanlib.FinAboveSupport.predAboveClean p j = i'}
const bij={...rev,name:'Fin.rev_bijective',binders:['x0'],args:['x0'],normalizedType:null,host:'by have invol : ∀ x1 : Fin x0, x1.rev.rev = x1 := fun x1 => Fin.eq_of_val_eq (certificate '+rev.args.slice(1).join(' ')+'); exact ⟨fun x y h => (invol x).symm.trans ((congrArg Fin.rev h).trans (invol y)),fun x => ⟨x.rev,invol x⟩⟩'}
save('.work/fin-gcd6/plans-surjective.json',JSON.stringify([rev,pred,bij]))

