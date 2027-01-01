import CastMapPrimePort
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesTrim
open Peanlib.CloudNatCastMapPrime
universe u
variable {α:Type u} {r:SetRel α α}
private def zeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
private theorem foldSucc {B:Type u} {n:Nat} (f:Fin (n+1)→B→B) (i:Nat) (hi:i+1≤n+1) (x:B) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  refine propagate (fun i=>∀ hi:i+1≤n+1,∀ x:B,Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x)) ?_ ?_ i hi x
  · intro hi x;rfl
  · intro i ih hi x;exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
private theorem ofFnSucc {n:Nat} (f:Fin (n+1)→α) : List.ofFn f=f (zeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  foldSucc (fun i x=>f i::x) n (Nat.le_refl _) []
private theorem tailOfFn (n:Nat) (f:Fin (n+1)→α) : (List.ofFn f).tail=List.ofFn (fun i:Fin n=>f i.succ) := by
  rw [ofFnSucc]
  rfl
private theorem prefixOfFn (n:Nat) (f:Fin (n+1)→α) : (List.ofFn f).dropLast=List.ofFn (fun i:Fin n=>f i.castSucc) := by
  refine propagate (fun n=>∀ f:Fin (n+1)→α,(List.ofFn f).dropLast=List.ofFn (fun i:Fin n=>f i.castSucc)) ?_ ?_ n f
  · intro f;rfl
  · intro k ih f
    rw [ofFnSucc (f:=f),ofFnSucc (f:=fun i:Fin (k+1)=>f i.castSucc)]
    have eq:=ofFnSucc (f:=fun i:Fin (k+1)=>f i.succ)
    have hh:=ih (fun i=>f i.succ)
    rw [eq] at hh
    rw [eq]
    exact congrArg (f (zeroIdx (k+1))::·) hh
theorem listErase (p:RelSeries r) (hp:p.length≠0) :
    List.ofFn p.eraseLast.toFun=(List.ofFn p.toFun).dropLast := by
  cases p with
  | mk n f step=>
    cases n with
    | zero=>exact False.elim (hp rfl)
    | succ n=>exact (prefixOfFn (n+1) f).symm
-- The same certified finite induction gives reconstruction after removing
-- the first position; dependent transports are computationally erased.
theorem listTail {p:RelSeries r} (hp:p.length≠0) :
    List.ofFn (p.tail hp).toFun=(List.ofFn p.toFun).tail := by
  cases p with
  | mk n f step=>
    cases n with
    | zero=>exact False.elim (hp rfl)
    | succ n=>
      exact (tailOfFn (n+1) f).symm
private theorem ofFnCongr (n:Nat) (a b:Fin n→α) (h:∀ i,a i=b i) : List.ofFn a=List.ofFn b := by
  refine propagate (fun n=>∀ a b:Fin n→α,(∀ i,a i=b i)→List.ofFn a=List.ofFn b) ?_ ?_ n a b h
  · intro a b h;rfl
  · intro k ih a b h
    rw [ofFnSucc,ofFnSucc,h (zeroIdx k)]
    exact congrArg (b (zeroIdx k)::·) (ih _ _ (fun i=>h i.succ))
private theorem cleanSubAdd (m v:Nat) (h:m≤v) : v-m+m=v := by
  induction m generalizing v with
  | zero=>rfl
  | succ m ih=>
    cases v with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ v=>rw [Nat.succ_sub_succ_eq_sub];exact congrArg Nat.succ (ih v (Nat.le_of_succ_le_succ h))
private theorem cleanSubLt {m n v:Nat} (h:m≤v) (hi:v<m+n) : v-m<n := by
  have hh : v-m+m<n+m := by rw [cleanSubAdd m v h,Nat.add_comm n m];exact hi
  exact Nat.lt_of_add_lt_add_right hh
private def appendFn {m n:Nat} (a:Fin m→α) (b:Fin n→α) (i:Fin (m+n)):α :=
  if h:i.val<m then a ⟨i.val,h⟩ else b ⟨i.val-m,cleanSubLt (Nat.le_of_not_gt h) i.isLt⟩
private theorem castOfFn {c d:Nat} (e:c=d) (f:Fin c→α) : List.ofFn f=List.ofFn (fun i:Fin d=>f (Fin.cast e.symm i)) := by
  cases e;rfl
private theorem appendFnList (m n:Nat) (a:Fin m→α) (b:Fin n→α) :
    List.ofFn (appendFn a b)=List.ofFn a++List.ofFn b := by
  refine propagate (fun m=>∀ n:Nat,∀ a:Fin m→α,∀ b:Fin n→α,List.ofFn (appendFn a b)=List.ofFn a++List.ofFn b) ?_ ?_ m n a b
  · intro n a b
    have h:0+n=n:=Nat.zero_add n
    rw [castOfFn h (appendFn a b)]
    have he:=ofFnCongr n (fun i=>appendFn a b (Fin.cast h.symm i)) b (fun i=>by
      unfold appendFn
      have hn:¬(Fin.cast h.symm i).val<0:=Nat.not_lt_zero _
      rw [dif_neg hn]
      rfl)
    exact he
  · intro k ih n a b
    have h:(k+1)+n=(k+n)+1:=Nat.succ_add k n
    -- use bound-transport helper instead of extensionality
    have hlen:∀ {c d:Nat} (e:c=d) (f:Fin c→α),List.ofFn f=List.ofFn (fun i:Fin d=>f (Fin.cast e.symm i)):=by
      intro c d e f;cases e;rfl
    rw [hlen h (appendFn a b),ofFnSucc,ofFnSucc (f:=a)]
    have hz:appendFn a b (Fin.cast h.symm (zeroIdx (k+n)))=a (zeroIdx k):=by
      unfold appendFn
      have hz:(Fin.cast h.symm (zeroIdx (k+n))).val<k+1:=Nat.succ_pos k
      rw [dif_pos hz]
      rfl
    rw [hz]
    have he:List.ofFn (fun i:Fin (k+n)=>appendFn a b (Fin.cast h.symm i.succ))=List.ofFn (appendFn (fun j=>a j.succ) b):=by
      refine ofFnCongr _ _ _ (fun i=>?_ )
      unfold appendFn
      by_cases hlt:i.val<k
      · have hpos:(Fin.cast h.symm i.succ).val<k+1:=Nat.succ_lt_succ hlt
        rw [dif_pos hpos,dif_pos hlt]
        rfl
      · have hn:¬(Fin.cast h.symm i.succ).val<k+1:=fun hc=>hlt (Nat.lt_of_succ_lt_succ hc)
        rw [dif_neg hn,dif_neg hlt]
        exact congrArg b (Fin.ext (Nat.succ_sub_succ_eq_sub _ _))
    rw [he,ih]
    rfl
private theorem cleanCastAdd {m n:Nat} (i:Fin (m+n)) (h:i.val<m) :
    Fin.castAdd n (⟨i.val,h⟩:Fin m)=i := Fin.ext rfl
private theorem cleanNatAdd {m n:Nat} (i:Fin (m+n)) (h:¬i.val<m) :
    Fin.natAdd m (⟨i.val-m,cleanSubLt (Nat.le_of_not_gt h) i.isLt⟩:Fin n)=i := by
  apply Fin.ext
  exact (Nat.add_comm m (i.val-m)).trans (cleanSubAdd m i.val (Nat.le_of_not_gt h))
private def appendNative {m n:Nat} (a:Fin m→α) (b:Fin n→α) (i:Fin (m+n)):α :=
  if h:i.val<m then Eq.ndrec (motive:=fun _ : Fin (m+n)=>α) (a ⟨i.val,h⟩) (cleanCastAdd i h)
  else Eq.ndrec (motive:=fun _ : Fin (m+n)=>α) (b ⟨i.val-m,cleanSubLt (Nat.le_of_not_gt h) i.isLt⟩) (cleanNatAdd i h)
private theorem constTransport {β:Type} {a b:β} (e:a=b) (v:α) :
    Eq.ndrec (motive:=fun _ : β=>α) v e=v := by cases e;rfl
private theorem nativePoint {m n:Nat} (a:Fin m→α) (b:Fin n→α) (i:Fin (m+n)):
    appendNative a b i=appendFn a b i := by
  unfold appendNative appendFn
  by_cases hlt:i.val<m
  · rw [dif_pos hlt,dif_pos hlt]
  · rw [dif_neg hlt,dif_neg hlt]
    exact constTransport _ _
private theorem finLengthCast (p q:Nat):(p+q+1)+1=(p+1)+(q+1):=by
  exact congrArg Nat.succ (Nat.succ_add p q).symm
set_option linter.unusedVariables false in
theorem listAppend (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r) :
    List.ofFn (fun i:Fin ((p.length+q.length+1)+1)=>appendNative p.toFun q.toFun (Fin.cast (finLengthCast p.length q.length) i))
      =List.ofFn p.toFun++List.ofFn q.toFun := by
  have h:∀ {c d:Nat} (e:c=d) (f:Fin d→α),List.ofFn (fun i:Fin c=>f (Fin.cast e i))=List.ofFn f:=by
    intro c d e f;cases e;rfl
  exact (h _ _).trans ((ofFnCongr _ _ _ (nativePoint p.toFun q.toFun)).trans (appendFnList _ _ _ _))
private theorem singletonFn (x:α):List.ofFn (fun _:Fin 1=>x)=[x]:=rfl
private theorem nativeList {m n:Nat} (a:Fin m→α) (b:Fin n→α) :
    List.ofFn (appendNative a b)=List.ofFn a++List.ofFn b :=
  (ofFnCongr _ _ _ (nativePoint a b)).trans (appendFnList _ _ _ _)
set_option linter.unusedVariables false in
theorem listCons (p:RelSeries r) (x:α) (hx:(x,p.toFun (zeroIdx p.length))∈r) :
    List.ofFn (fun i:Fin ((0+p.length+1)+1)=>appendNative (fun _:Fin 1=>x) p.toFun (Fin.cast (finLengthCast 0 p.length) i))
      = x::List.ofFn p.toFun := by
  have e:∀ {c d:Nat} (h:c=d) (f:Fin d→α),List.ofFn (fun i:Fin c=>f (Fin.cast h i))=List.ofFn f:=by
    intro c d h f;cases h;rfl
  exact (e _ _).trans (nativeList _ _)
set_option linter.unusedVariables false in
theorem listSnoc (p:RelSeries r) (x:α) (hx:(p.last,x)∈r) :
    List.ofFn (fun i:Fin ((p.length+0+1)+1)=>appendNative p.toFun (fun _:Fin 1=>x) (Fin.cast (finLengthCast p.length 0) i))
      = List.ofFn p.toFun++[x] := by
  have e:∀ {c d:Nat} (h:c=d) (f:Fin d→α),List.ofFn (fun i:Fin c=>f (Fin.cast h i))=List.ofFn f:=by
    intro c d h f;cases h;rfl
  exact (e _ _).trans (nativeList _ _)
end Peanlib.CloudRelSeriesTrim
#print axioms Peanlib.CloudRelSeriesTrim.listErase
#print axioms Peanlib.CloudRelSeriesTrim.listTail
#print axioms Peanlib.CloudRelSeriesTrim.listAppend

#print axioms Peanlib.CloudRelSeriesTrim.appendFn
#print axioms Peanlib.CloudRelSeriesTrim.appendFnList
#print axioms Peanlib.CloudRelSeriesTrim.listCons
#print axioms Peanlib.CloudRelSeriesTrim.listSnoc
