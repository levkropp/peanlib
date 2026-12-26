import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.Fin.Basic\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('abbrev VecShift')[0]+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeFinEquivArithmetic.lean.inc')+'\nuniverse u v\n'
const c=(source,type,intro,proof)=>['fin_equiv_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : FECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative',E=`finSumEquivCF ${C} m n`,N=`finNatEquivCF ${C} n`
const cases=[
c('finSumFinEquiv_apply_left',`∀ {m n:Nat} (i:Fin m),(${E}).toFun (Sum.inl i)=Fin.castAdd n i`,'m n i',`exact feForwardViaInv (${E}) (Sum.inl i) (Fin.castAdd n i) (finSplitCastAddPA cert i)`),
c('finSumFinEquiv_apply_right',`∀ {m n:Nat} (i:Fin n),(${E}).toFun (Sum.inr i)=Fin.natAdd m i`,'m n i',`exact feForwardViaInv (${E}) (Sum.inr i) (Fin.natAdd m i) (finSplitNatAddPA cert i)`),
c('finSumFinEquiv_symm_apply_castAdd',`∀ {m n:Nat} (i:Fin m),(${E}).invFun (Fin.castAdd n i)=Sum.inl i`,'m n i','exact finSplitCastAddPA cert i'),
c('finSumFinEquiv_symm_apply_castSucc',`∀ {m:Nat} (i:Fin m),(finSumEquivCF ${C} m 1).invFun i.castSucc=Sum.inl i`,'m i','exact finSplitCastAddPA cert i'),
c('finSumFinEquiv_symm_apply_natAdd',`∀ {m n:Nat} (i:Fin n),(${E}).invFun (Fin.natAdd m i)=Sum.inr i`,'m n i','exact finSplitNatAddPA cert i'),
c('finSumFinEquiv_symm_last',`∀ {n:Nat},(finSumEquivCF ${C} n 1).invFun (Fin.last n)=Sum.inr ⟨0,Nat.zero_lt_succ 0⟩`,'n','exact finSplitNatAddPA cert (⟨0,Nat.zero_lt_succ 0⟩:Fin 1)'),
c('finSumNatEquiv_apply_left',`∀ {n:Nat} (i:Fin n),(${N}).toFun (Sum.inl i)=i.val`,'n i',`exact feForwardViaInv (${N}) (Sum.inl i) i.val (finNatSplitLtPA cert i.isLt)`),
c('finSumNatEquiv_apply_right',`∀ {n:Nat} (i:Nat),(${N}).toFun (Sum.inr i)=n+i`,'n i',`exact feForwardViaInv (${N}) (Sum.inr i) (n+i) ((finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i)))`),
c('finSumNatEquiv_symm_apply_of_lt',`∀ {n i:Nat} (h:i<n),(${N}).invFun i=Sum.inl ⟨i,h⟩`,'n i h','exact finNatSplitLtPA cert h'),
c('finSumNatEquiv_symm_apply_of_ge',`∀ {n i:Nat},n≤i→(${N}).invFun i=Sum.inr (i-n)`,'n i h','exact finNatSplitGePA cert h'),
c('finSumNatEquiv_symm_apply_fin',`∀ {n:Nat} (i:Fin n),(${N}).invFun i.val=Sum.inl i`,'n i','exact finNatSplitLtPA cert i.isLt'),
c('finSumNatEquiv_symm_apply_add_left',`∀ {n:Nat} (i:Nat),(${N}).invFun (i+n)=Sum.inr i`,'n i',`rw [Nat.add_comm i n]\nexact (finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i))`),
c('finSumNatEquiv_symm_apply_add_right',`∀ {n:Nat} (i:Nat),(${N}).invFun (n+i)=Sum.inr i`,'n i','exact (finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i))'),
c('isLeft_finSumNatEquiv_symm_apply',`∀ {n:Nat} (i:Nat),((${N}).invFun i).isLeft=decide (i<n)`,'n i','exact finNatIsLeftPA cert n i'),
c('isRight_finSumNatEquiv_symm_apply',`∀ {n:Nat} (i:Nat),((${N}).invFun i).isRight=decide (n≤i)`,'n i','exact finNatIsRightPA cert n i'),
c('finAddFlip_apply_castAdd',`∀ {m:Nat} (i:Fin m) (n:Nat),finFlipCF ${C} (Fin.castAdd n i)=Fin.natAdd n i`,'m i n','exact finFlipCastAddPA cert i'),
c('finAddFlip_apply_natAdd',`∀ {n:Nat} (i:Fin n) (m:Nat),finFlipCF ${C} (Fin.natAdd m i)=Fin.castAdd m i`,'n i m','exact finFlipNatAddPA cert i'),
c('finAddFlip_apply_mk_left',`∀ {m n k:Nat} (_h:k<m) (hk:k<m+n) (hnk:n+k<n+m),finFlipCF ${C} (⟨k,hk⟩:Fin (m+n))=⟨n+k,hnk⟩`,'m n k h hk hnk','exact finFlipCastAddPA cert (⟨k,h⟩:Fin m)'),
c('finAddFlip_apply_mk_right',`∀ {m n k:Nat} (h1:m≤k) (h2:k<m+n),finFlipCF ${C} (⟨k,h2⟩:Fin (m+n))=⟨k-m,feLeft ${C} (n:=m) (feDiff ${C} (feAddSubCF h1) h2)⟩`,'m n k h1 h2',`unfold finFlipCF\nrw [finSplitRightAtPA cert _ h1]\nrfl`)
]
await groupedCohort({stage:process.argv[2],taskId:'finequiv_c0892d67811d429e',cohort:'fin-equiv-arithmetic',host,cases,description:'New independent PA arithmetic receipt for bounded interval addition split, right offset subtraction, cancellation and rank bounds. Exact native Fin+Fin and Fin+Nat equivalence inverse/forward maps and block rotation; actual dependent Fin.addCases transport cloned by proof irrelevance, not a semantic-only substitute.'})
