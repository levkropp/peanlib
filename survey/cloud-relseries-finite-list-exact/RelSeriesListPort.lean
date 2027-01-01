import CastMapPrimePort
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesList
open Peanlib.CloudNatCastMapPrime
universe u
variable {α:Type u} {r:SetRel α α}
set_option linter.unusedSectionVars false
private def zeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
private theorem foldSucc {B:Type u} {n:Nat} (f:Fin (n+1)→B→B) (i:Nat) (hi:i+1≤n+1) (x:B) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
private theorem ofFnSucc {n:Nat} (f:Fin (n+1)→α) : List.ofFn f=f (zeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  foldSucc (fun i x=>f i::x) n (Nat.le_refl _) []
private theorem lengthFn (n:Nat) (f:Fin n→α):(List.ofFn f).length=n := by
  refine propagate (fun n=>∀ f:Fin n→α,(List.ofFn f).length=n) ?_ ?_ n f
  · intro f;rfl
  · intro k ih f;rw [ofFnSucc];exact congrArg Nat.succ (ih _)
private theorem getChange (l t:List α) (e:l=t) (i:Nat) (hi:i<l.length) (hj:i<t.length) : l.get ⟨i,hi⟩=t.get ⟨i,hj⟩ := by
  cases e;rfl
private theorem getFn (n:Nat) (f:Fin n→α) (i:Nat) (hi:i<(List.ofFn f).length) (hj:i<n) :
    (List.ofFn f).get ⟨i,hi⟩=f ⟨i,hj⟩ := by
  refine propagate (fun n=>∀ f:Fin n→α,∀ i:Nat,∀ hi:i<(List.ofFn f).length,∀ hj:i<n,(List.ofFn f).get ⟨i,hi⟩=f ⟨i,hj⟩) ?_ ?_ n f i hi hj
  · intro f i hi hj;exact False.elim (Nat.not_lt_zero _ hj)
  · intro k ih f i hi hj
    cases i with
    | zero =>
      have e:List.ofFn f=f (zeroIdx k)::List.ofFn (fun j:Fin k=>f j.succ):=ofFnSucc f
      exact (getChange _ _ e 0 hi (Nat.succ_pos _)).trans rfl
    | succ i =>
      have hi':i<(List.ofFn (fun j:Fin k=>f j.succ)).length:= (lengthFn k _).symm ▸ Nat.lt_of_succ_lt_succ hj
      have h:=ih (fun j=>f j.succ) i hi' (Nat.lt_of_succ_lt_succ hj)
      have e:List.ofFn f=f (zeroIdx k)::List.ofFn (fun j:Fin k=>f j.succ):=ofFnSucc f
      exact (getChange _ _ e (i+1) hi (Nat.succ_lt_succ hi')).trans h
theorem len (x:RelSeries r) : (List.ofFn x.toFun).length=x.length+1 := lengthFn _ _
private theorem nonnil (x:RelSeries r) : List.ofFn x.toFun≠[] := by
  intro h
  exact Nat.noConfusion ((len x).symm.trans (congrArg List.length h))
theorem nonNil (x:RelSeries r): List.ofFn x.toFun≠[] := nonnil x
theorem getElemCF (p:RelSeries r) {i:Nat} (hi:i<(List.ofFn p.toFun).length) :
    (List.ofFn p.toFun)[i]=p.toFun ⟨i,len p ▸ hi⟩ := getFn _ _ _ hi (len p ▸ hi)
private theorem headRead (l:List α) (h:l≠[]) (hi:0<l.length) : l.head h=l.get ⟨0,hi⟩ := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>rfl
theorem headList (p:RelSeries r):(List.ofFn p.toFun).head (nonnil p)=p.toFun (zeroIdx p.length) := by
  have hi:0<(List.ofFn p.toFun).length := (len p).symm ▸ Nat.succ_pos _
  exact (headRead _ _ hi).trans (getFn _ _ 0 hi (Nat.succ_pos _))
theorem getZeroHead (p:RelSeries r): (List.ofFn p.toFun)[0]'((len p).symm ▸ Nat.succ_pos _)=p.toFun (zeroIdx p.length) :=
  getFn _ _ 0 _ (Nat.succ_pos _)
private theorem lastRead (l:List α) (h:l≠[]) (hi:l.length-1<l.length) :
    l.getLast h=l.get ⟨l.length-1,hi⟩ := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b t=>
      have ht : (b::t).length-1<(b::t).length:=Nat.lt_succ_self _
      exact ih (fun e=>by cases e) ht
theorem lastList (p:RelSeries r):(List.ofFn p.toFun).getLast (nonnil p)=p.last := by
  have hi : p.length < (List.ofFn p.toFun).length := (len p).symm ▸ Nat.lt_succ_self _
  have e : (List.ofFn p.toFun).length-1=p.length := by rw [len];rfl
  have h': (List.ofFn p.toFun).length-1<(List.ofFn p.toFun).length:=e.symm ▸ hi
  have h:=lastRead _ (nonnil p) h'
  have hj : (List.ofFn p.toFun).length-1 < p.length+1 := e.symm ▸ Nat.lt_succ_self _
  have hget:=getFn _ p.toFun ((List.ofFn p.toFun).length-1) h' hj
  exact h.trans (hget.trans (congrArg p.toFun (Fin.ext e)))
private theorem memFn (n:Nat) (f:Fin n→α) (a:α):a∈List.ofFn f↔∃ i:Fin n,f i=a := by
  refine propagate (fun n=>∀ f:Fin n→α,∀ a:α,a∈List.ofFn f↔∃ i:Fin n,f i=a) ?_ ?_ n f a
  · intro f a;constructor
    · intro h;cases h
    · intro ⟨i,_⟩;exact Fin.elim0 i
  · intro k ih f a
    rw [ofFnSucc]
    constructor
    · intro h
      cases h with
      | head=>exact ⟨zeroIdx k,rfl⟩
      | tail _ h=>
        obtain ⟨i,hi⟩:=(ih (fun j=>f j.succ) a).mp h
        exact ⟨i.succ,hi⟩
    · intro ⟨i,hi⟩
      cases i with
      | mk i ht=>
        cases i with
        | zero=>exact hi ▸ List.Mem.head _
        | succ i=>exact List.Mem.tail _ ((ih (fun j=>f j.succ) a).mpr ⟨⟨i,Nat.lt_of_succ_lt_succ ht⟩,hi⟩)
theorem memList {s:RelSeries r} {x:α} : x∈List.ofFn s.toFun↔∃ i:Fin (s.length+1),s.toFun i=x :=
  memFn _ _ _
private theorem chainFn (n:Nat) (f:Fin (n+1)→α)
    (h:∀ i:Fin n, (f i.castSucc,f i.succ)∈r) : List.IsChain (fun a b=>(a,b)∈r) (List.ofFn f) := by
  refine propagate (fun n=>∀ f:Fin (n+1)→α,(∀ i:Fin n,(f i.castSucc,f i.succ)∈r)→List.IsChain (fun a b=>(a,b)∈r) (List.ofFn f)) ?_ ?_ n f h
  · intro f h;rw [ofFnSucc];exact .singleton _
  · intro k ih f h
    rw [ofFnSucc]
    refine .cons (ih (fun j=>f j.succ) (fun i=>h i.succ)) ?_
    intro y hy
    rw [ofFnSucc] at hy
    change y∈some (f (zeroIdx k).succ) at hy
    have he : y=f (zeroIdx k).succ := by cases hy; rfl
    rw [he]
    exact h (zeroIdx k)
theorem chainList (p:RelSeries r) : List.IsChain (fun a b=>(a,b)∈r) (List.ofFn p.toFun) :=
  chainFn p.length p.toFun p.step
private theorem restoreLen (l:List α) (h:l≠[]) : l.length-1+1=l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>rfl
private theorem adjacentList (l:List α) (h:List.IsChain (fun a b=>(a,b)∈r) l)
    (i:Nat) (hi:i+1<l.length) :
    (l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩,l.get ⟨i+1,hi⟩)∈r := by
  have h' := propagate (fun n=>∀ l:List α,l.length≤n→List.IsChain (fun a b=>(a,b)∈r) l→
      ∀ i:Nat,∀ hi:i+1<l.length,
      (l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self i) hi⟩,l.get ⟨i+1,hi⟩)∈r) ?_ ?_ l.length
  · exact h' l (Nat.le_refl _) h i hi
  · intro l hl h i hi
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hi)
    | cons a l=>exact False.elim (Nat.not_succ_le_zero _ hl)
  · intro k ih l hl h i hi
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hi)
    | cons a l=>
      cases l with
      | nil=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
      | cons b t=>
        cases h with
        | cons_cons hab ht =>
          cases i with
          | zero=>exact hab
          | succ i=>exact ih (b::t) (Nat.le_of_succ_le_succ hl) ht i (Nat.lt_of_succ_lt_succ hi)
private def fromListClean (l:List α) (h:l≠[]) (chain:List.IsChain (fun a b=>(a,b)∈r) l):RelSeries r where
  length := l.length-1
  toFun i := l.get ⟨i.val, (Eq.mp (congrArg (fun k=>i.val<k) (restoreLen l h)) i.isLt)⟩
  step i := adjacentList l chain i.val ((Eq.mp (congrArg (fun k=>i.val+1<k) (restoreLen l h)) (Nat.succ_lt_succ i.isLt)))
private theorem ofFnInverse (l:List α) : List.ofFn (fun i:Fin l.length=>l.get i)=l := by
  have hh:=propagate (fun n=>∀ l:List α,l.length≤n→List.ofFn (fun i:Fin l.length=>l.get i)=l) ?_ ?_ l.length
  · exact hh l (Nat.le_refl _)
  · intro l hl
    cases l with
    | nil=>rfl
    | cons a l=>exact False.elim (Nat.not_succ_le_zero _ hl)
  · intro k ih l hl
    cases l with
    | nil=>rfl
    | cons a l=>
      rw [ofFnSucc]
      exact congrArg (a::·) (ih l (Nat.le_of_succ_le_succ hl))
theorem listFrom (l:List α) (h:l≠[]) (chain:List.IsChain (fun a b=>(a,b)∈r) l) :
    List.ofFn (fromListClean (r:=r) l h chain).toFun=l := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact ofFnInverse (a::l)
theorem headFrom (l:List α) (h:l≠[]) (chain:List.IsChain (fun a b=>(a,b)∈r) l) :
    (fromListClean (r:=r) l h chain).toFun (zeroIdx (fromListClean (r:=r) l h chain).length)=l.head h := by
  have hh:=headList (fromListClean (r:=r) l h chain)
  have e:=listFrom l h chain
  have he : (List.ofFn (fromListClean (r:=r) l h chain).toFun).head (nonnil _)=l.head h := by
    have hpos : 0<l.length := by cases l with
      | nil=>exact False.elim (h rfl)
      | cons a t=>exact Nat.succ_pos _
    have hpos' : 0<(List.ofFn (fromListClean (r:=r) l h chain).toFun).length := (congrArg List.length e).symm ▸ hpos
    exact (headRead _ _ hpos').trans ((getChange _ _ e 0 hpos' hpos).trans (headRead _ h hpos).symm)
  exact hh.symm.trans he
end Peanlib.CloudRelSeriesList
#print axioms Peanlib.CloudRelSeriesList.len
#print axioms Peanlib.CloudRelSeriesList.nonNil
#print axioms Peanlib.CloudRelSeriesList.getElemCF
#print axioms Peanlib.CloudRelSeriesList.headList
#print axioms Peanlib.CloudRelSeriesList.getZeroHead
#print axioms Peanlib.CloudRelSeriesList.lastList
#print axioms Peanlib.CloudRelSeriesList.memList

#print axioms Peanlib.CloudRelSeriesList.chainList
#print axioms Peanlib.CloudRelSeriesList.listFrom
#print axioms Peanlib.CloudRelSeriesList.headFrom
