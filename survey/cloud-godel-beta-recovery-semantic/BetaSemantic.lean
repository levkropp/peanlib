import Replay
import BetaTop
namespace Peanlib.CloudGodel
open Peanlib.FinTableBase
set_option maxHeartbeats 16000000

def listFromCode (A B n:Nat):List Nat := List.ofFn (fun i:Fin n=>A%modulus B i.val)
theorem listLength (A B n:Nat) : (listFromCode A B n).length=n := by simp [listFromCode]
theorem listCell (A B n:Nat) (i:Fin (listFromCode A B n).length) : Cell A B i.val (listData (listFromCode A B n) i) := by
  apply cellRead.mpr
  have hi : i.val < (List.ofFn (fun j:Fin n=>A%modulus B j.val)).length := i.isLt
  change (List.ofFn (fun j:Fin n=>A%modulus B j.val))[i.val]'hi = _
  rw [List.getElem_ofFn]

theorem appendFromRaw (raw:BetaRaw) : AppendLaw := by
  intro A B n y
  let l:=List.ofFn (fun i:Fin (n+1)=>if i.val=n then y else A%modulus B i.val)
  let cd:=Nat.unpair (Nat.unbeta l)
  have len:l.length=n+1 := by simp [l]
  have allRead : ∀ i:Nat, i<n+1→ cd.1%modulus cd.2 i=(if i=n then y else A%modulus B i) := by
    intro i hi
    let j:Fin l.length:=⟨i,len.symm ▸ hi⟩
    have hh:=raw l j
    change cd.1%modulus cd.2 i=l[j] at hh
    have ee : l[j]= (if i=n then y else A%modulus B i) := by
      have hidx : i < (List.ofFn (fun k:Fin (n+1)=>if k.val=n then y else A%modulus B k.val)).length := j.isLt
      change (List.ofFn (fun k:Fin (n+1)=>if k.val=n then y else A%modulus B k.val))[i]'hidx = _
      rw [List.getElem_ofFn]
    exact hh.trans ee
  apply neIff.mpr
  refine ⟨cd.1,neIff.mpr ⟨cd.2,npIff.mpr ⟨?_,?_⟩⟩⟩
  · apply cellRead.mpr
    simpa using (allRead n (Nat.lt_succ_self _)).symm
  · intro i x hi hx
    have h:= (nLtIff _ _).mp hi
    apply cellRead.mpr
    rw [allRead i (Nat.lt_trans h (Nat.lt_succ_self _)),if_neg (Nat.ne_of_lt h)]
    exact cellRead.mp hx

theorem nativeRead {l:List Nat} {A B f r:Nat} (h:∀ i:Fin l.length,Cell A B i.val (listData l i)) (hf:f=Nat.factorial (top l+1)) (hc:CRTG A B l.length f r) : ∀ i:Fin l.length,Nat.ModEq (coprimesCF (listData l) i) r (listData l i) := by
  intro i
  subst f
  exact modGIff.mp (hc i.val _ ((nLtIff _ _).mpr i.isLt) (h i))
theorem graphRead {l:List Nat} {A B f r:Nat} (h:∀ i:Fin l.length,Cell A B i.val (listData l i)) (hf:f=Nat.factorial (top l+1)) (hc:∀ i:Fin l.length,Nat.ModEq (coprimesCF (listData l) i) r (listData l i)) : CRTG A B l.length f r := by
  intro j x hj hx
  subst f
  let i:Fin l.length:=⟨j,(nLtIff _ _).mp hj⟩
  have e:=cellUnique hx (h i)
  rw [e]
  exact modGIff.mpr (hc i)

theorem totalFromNative : TotalLaw := by
  intro A B C D n t f P hs hf hb hstep hp
  let l:=listFromCode A B n
  have len:l.length=n := listLength A B n
  rw [←len] at hs hstep hp
  have hdata:∀ i:Fin l.length,Cell A B i.val (listData l i) := by
    intro i
    exact listCell A B _ i
  have et:=supValue l A B t hdata hs
  have ef:=factValue hf
  rw [et] at ef
  have ep:=prodValue hb hstep hp
  rw [ef] at ep
  apply neIff.mpr
  refine ⟨(crtList l).val,npIff.mpr ⟨(nLtIff _ _).mpr ?_,(len ▸ graphRead hdata ef (crtList l).property)⟩⟩
  rw [ep]
  exact nativeProdBound l

theorem uniqueFromNative : UniqueLaw := by
  intro A B C D n t f P r w hs hf hb hstep hp hr hc hw hd
  let l:=listFromCode A B n
  have len:l.length=n := listLength A B n
  rw [←len] at hs hstep hp hc hd
  have hdata:∀ i:Fin l.length,Cell A B i.val (listData l i) := by
    intro i
    exact listCell A B _ i
  have ef:= (factValue hf).trans (congrArg (fun x=>Nat.factorial (x+1)) (supValue l A B t hdata hs))
  have ep:=prodValue hb hstep hp
  rw [ef,finProdNative] at ep
  apply crtUnique l r w
  · change r<∏ i:Fin l.length,modulus (Nat.factorial (top l+1)) i.val
    rw [←ep]; exact (nLtIff _ _).mp hr
  · change w<∏ i:Fin l.length,modulus (Nat.factorial (top l+1)) i.val
    rw [←ep]; exact (nLtIff _ _).mp hw
  · intro i
    exact (nativeRead hdata ef hc i).trans (nativeRead hdata ef hd i).symm

theorem readFromRaw (raw:BetaRaw) : ReadLaw := by
  intro A B C D n t f P r j x hs hf hb hstep hp hr hc hj hx
  let l:=listFromCode A B n
  have len:l.length=n := listLength A B n
  rw [←len] at hs hstep hp hc hj
  have hdata:∀ i:Fin l.length,Cell A B i.val (listData l i) := by
    intro i
    exact listCell A B _ i
  have ef:= (factValue hf).trans (congrArg (fun x=>Nat.factorial (x+1)) (supValue l A B t hdata hs))
  have ep:=prodValue hb hstep hp
  rw [ef,finProdNative] at ep
  have eqr:r=(crtList l).val := by
    apply crtUnique l r (crtList l).val
    · change r<∏ i:Fin l.length,modulus (Nat.factorial (top l+1)) i.val
      rw [←ep]; exact (nLtIff _ _).mp hr
    · exact crtBound l
    · intro i
      exact (nativeRead hdata ef hc i).trans ((crtList l).property i).symm
  let i:Fin l.length:=⟨j,(nLtIff _ _).mp hj⟩
  have rawEq:=raw l i
  rw [rawBeta l i] at rawEq
  have ex:=cellUnique hx (hdata i)
  apply cellRead.mpr
  rw [ef,eqr,ex]
  exact rawEq.symm

theorem rawToCoded (h:BetaRaw) : BetaCoded :=
  npIff.mpr ⟨appendFromRaw h,npIff.mpr ⟨npIff.mpr ⟨totalFromNative,uniqueFromNative⟩,readFromRaw h⟩⟩

theorem codedToRaw (h:BetaCoded) : BetaRaw := by
  classical
  obtain ⟨append,more⟩:=npIff.mp h
  obtain ⟨_,read⟩:=npIff.mp more
  intro l i
  let f:=Nat.factorial (top l+1)
  obtain ⟨A,ha⟩:=neIff.mp (tableExists append (readData (listData l)) l.length)
  obtain ⟨B,ht⟩:=neIff.mp ha
  obtain ⟨C,hc⟩:=neIff.mp (tableExists append (finiteProd f) (l.length+1))
  obtain ⟨D,pt⟩:=neIff.mp hc
  obtain ⟨hb,hs,hp⟩:=prodRealize pt
  have hdata:∀ j:Fin l.length, Cell A B j.val (listData l j) := by
    intro j
    have hh:=ht j.val ((nLtIff _ _).mpr j.isLt)
    simpa [readData,j.isLt] using hh
  have hs0:=supRealize l A B ht
  have hf:=factRealize append (top l+1)
  have hr:NLt (crtList l).val (finiteProd f l.length) := (nLtIff _ _).mpr (nativeProdBound l)
  have hcrt:=graphRead hdata rfl (crtList l).property
  have hd:=read A B C D l.length (top l) f (finiteProd f l.length) (crtList l).val i.val (listData l i) hs0 hf hb hs hp hr hcrt ((nLtIff _ _).mpr i.isLt) (hdata i)
  rw [rawBeta l i]
  exact (cellRead.mp hd).symm

theorem codedTarget : BetaCoded := Replay.exportedNegative
theorem semantic : BetaRaw↔BetaCoded := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : BetaRaw := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.CloudGodel
