import CastMapPrimePort
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesConcatIndex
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
private theorem listErase (p:RelSeries r) (hp:p.length≠0) :
    List.ofFn p.eraseLast.toFun=(List.ofFn p.toFun).dropLast := by
  cases p with
  | mk n f step=>
    cases n with
    | zero=>exact False.elim (hp rfl)
    | succ n=>exact (prefixOfFn (n+1) f).symm
-- The same certified finite induction gives reconstruction after removing
-- the first position; dependent transports are computationally erased.
private theorem listTail {p:RelSeries r} (hp:p.length≠0) :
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
private theorem listAppend (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r) :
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
private theorem listCons (p:RelSeries r) (x:α) (hx:(x,p.toFun (zeroIdx p.length))∈r) :
    List.ofFn (fun i:Fin ((0+p.length+1)+1)=>appendNative (fun _:Fin 1=>x) p.toFun (Fin.cast (finLengthCast 0 p.length) i))
      = x::List.ofFn p.toFun := by
  have e:∀ {c d:Nat} (h:c=d) (f:Fin d→α),List.ofFn (fun i:Fin c=>f (Fin.cast h i))=List.ofFn f:=by
    intro c d h f;cases h;rfl
  exact (e _ _).trans (nativeList _ _)
set_option linter.unusedVariables false in
private theorem listSnoc (p:RelSeries r) (x:α) (hx:(p.last,x)∈r) :
    List.ofFn (fun i:Fin ((p.length+0+1)+1)=>appendNative p.toFun (fun _:Fin 1=>x) (Fin.cast (finLengthCast p.length 0) i))
      = List.ofFn p.toFun++[x] := by
  have e:∀ {c d:Nat} (h:c=d) (f:Fin d→α),List.ofFn (fun i:Fin c=>f (Fin.cast h i))=List.ofFn f:=by
    intro c d h f;cases h;rfl
  exact (e _ _).trans (nativeList _ _)
private theorem lenFn (n:Nat) (f:Fin n→α):(List.ofFn f).length=n := by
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
      have hi':i<(List.ofFn (fun j:Fin k=>f j.succ)).length:= (lenFn k _).symm ▸ Nat.lt_of_succ_lt_succ hj
      have h:=ih (fun j=>f j.succ) i hi' (Nat.lt_of_succ_lt_succ hj)
      have e:List.ofFn f=f (zeroIdx k)::List.ofFn (fun j:Fin k=>f j.succ):=ofFnSucc f
      exact (getChange _ _ e (i+1) hi (Nat.succ_lt_succ hi')).trans h
private theorem getAppendLeft (l t:List α) (i:Nat) (hi:i<l.length) (hj:i<(l++t).length) :
    (l++t).get ⟨i,hj⟩=l.get ⟨i,hi⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
private theorem getAppendRight (l t:List α) (i:Nat) (hi:i<t.length) (hj:l.length+i<(l++t).length) :
    (l++t).get ⟨l.length+i,hj⟩=t.get ⟨i,hi⟩ := by
  induction l with
  | nil=>exact congrArg t.get (Fin.ext (Nat.zero_add i))
  | cons a l ih=>
    have e:(a::l).length+i=(l.length+i)+1:=Nat.succ_add l.length i
    have hj':l.length+i<(l++t).length := by
      have hh: (l.length+i)+1 < (a::(l++t)).length := e▸hj
      exact Nat.lt_of_succ_lt_succ hh
    have zz: (⟨(a::l).length+i,hj⟩:Fin (a::(l++t)).length)=⟨l.length+i+1,Nat.succ_lt_succ hj'⟩:=Fin.ext e
    exact (congrArg (fun z=>(a::(l++t)).get z) zz).trans (ih hj')
private theorem indexedLeft {m n:Nat} (a:Fin m→α) (b:Fin n→α) (i:Fin m):
    appendNative a b (Fin.castAdd n i)=a i := by
  have e:=nativeList a b
  have hi:i.val<(List.ofFn (appendNative a b)).length := (lenFn _ _).symm ▸ (Fin.castAdd n i).isLt
  have ha:i.val<(List.ofFn a).length := (lenFn _ _).symm ▸ i.isLt
  have hb:i.val<((List.ofFn a)++(List.ofFn b)).length := (congrArg List.length e) ▸ hi
  exact (getFn _ _ i.val hi (Fin.castAdd n i).isLt).symm.trans ((getChange _ _ e i.val hi hb).trans ((getAppendLeft _ _ i.val ha hb).trans (getFn _ _ i.val ha i.isLt)))
private theorem indexedRight {m n:Nat} (a:Fin m→α) (b:Fin n→α) (i:Fin n):
    appendNative a b (Fin.natAdd m i)=b i := by
  have e:=nativeList a b
  have hi:m+i.val<(List.ofFn (appendNative a b)).length := (lenFn _ _).symm ▸ (Fin.natAdd m i).isLt
  have hb:i.val<(List.ofFn b).length := (lenFn _ _).symm ▸ i.isLt
  have ha:m+i.val<((List.ofFn a)++(List.ofFn b)).length := (congrArg List.length e) ▸ hi
  have ev:(List.ofFn a).length+i.val=m+i.val := congrArg (·+i.val) (lenFn _ _)
  have hh:(List.ofFn a).length+i.val<((List.ofFn a)++(List.ofFn b)).length:=ev.symm▸ha
  exact (getFn _ _ (m+i.val) hi (Fin.natAdd m i).isLt).symm.trans ((getChange _ _ e _ hi ha).trans ((congrArg (List.get (List.ofFn a++List.ofFn b)) (Fin.ext ev.symm)).trans ((getAppendRight _ _ _ hb hh).trans (getFn _ _ _ hb i.isLt))))
set_option linter.unusedVariables false in
theorem appLeft (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r)
    (i:Fin (p.length+1)) :
    appendNative p.toFun q.toFun (Fin.cast (finLengthCast p.length q.length) (Fin.cast (finLengthCast p.length q.length).symm (Fin.castAdd (q.length+1) i)))=p.toFun i :=
  indexedLeft p.toFun q.toFun i
set_option linter.unusedVariables false in
theorem appRight (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r)
    (i:Fin (q.length+1)) :
    appendNative p.toFun q.toFun (Fin.cast (finLengthCast p.length q.length) (Fin.cast (finLengthCast p.length q.length).symm (Fin.natAdd (p.length+1) i)))=q.toFun i :=
  indexedRight p.toFun q.toFun i
set_option linter.unusedVariables false in
theorem headApp (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r) :
    appendNative p.toFun q.toFun (Fin.cast (finLengthCast p.length q.length) (zeroIdx (p.length+q.length+1)))=p.toFun (zeroIdx p.length) :=
  indexedLeft p.toFun q.toFun (zeroIdx p.length)
set_option linter.unusedVariables false in
theorem lastApp (p q:RelSeries r) (connect:(p.last,q.toFun (zeroIdx q.length))∈r) :
    appendNative p.toFun q.toFun (Fin.cast (finLengthCast p.length q.length) (Fin.last (p.length+q.length+1)))=q.last := by
  have e:Fin.cast (finLengthCast p.length q.length) (Fin.last (p.length+q.length+1))=Fin.natAdd (p.length+1) (Fin.last q.length) := by
    apply Fin.ext
    exact (Nat.succ_add p.length q.length).symm
  rw [e]
  exact indexedRight p.toFun q.toFun (Fin.last q.length)
set_option linter.unusedVariables false in
theorem consIndex (s:RelSeries r) (a:α) (h:(a,s.toFun (zeroIdx s.length))∈r) (i:Fin (s.length+1)) :
    appendNative (fun _:Fin 1=>a) s.toFun (Fin.cast (finLengthCast 0 s.length)
      (Fin.cast (show s.length+1+1=(0+s.length+1)+1 from congrArg (fun k=>k+1+1) (Nat.zero_add s.length).symm) i.succ))=s.toFun i := by
  have e:Fin.cast (finLengthCast 0 s.length)
      (Fin.cast (show s.length+1+1=(0+s.length+1)+1 from congrArg (fun k=>k+1+1) (Nat.zero_add s.length).symm) i.succ)=Fin.natAdd 1 i:=Fin.ext (Nat.one_add i.val).symm
  rw [e]
  exact indexedRight (fun _:Fin 1=>a) s.toFun i
set_option linter.unusedVariables false in
theorem snocIndex (s:RelSeries r) (a:α) (h:(s.last,a)∈r) (i:Fin (s.length+1)) :
    appendNative s.toFun (fun _:Fin 1=>a) (Fin.cast (finLengthCast s.length 0) i.castSucc)=s.toFun i :=
  indexedLeft s.toFun (fun _:Fin 1=>a) i
set_option linter.unusedVariables false in
theorem snocIndexCast (s:RelSeries r) (a:α) (h:(s.last,a)∈r) (i:Fin (s.length+1)) :
    appendNative s.toFun (fun _:Fin 1=>a) (Fin.cast (finLengthCast s.length 0) (Fin.cast (show s.length+1+1=(s.length+0+1)+1 from rfl) i.castSucc))=s.toFun i :=
  indexedLeft s.toFun (fun _:Fin 1=>a) i
set_option linter.unusedVariables false in
theorem headSnoc (p:RelSeries r) (a:α) (h:(p.last,a)∈r) :
    appendNative p.toFun (fun _:Fin 1=>a) (Fin.cast (finLengthCast p.length 0) (zeroIdx (p.length+0+1)))=p.toFun (zeroIdx p.length) :=
  indexedLeft p.toFun (fun _:Fin 1=>a) (zeroIdx p.length)
set_option linter.unusedVariables false in
theorem lastSnoc (p:RelSeries r) (a:α) (h:(p.last,a)∈r) :
    appendNative p.toFun (fun _:Fin 1=>a) (Fin.cast (finLengthCast p.length 0) (Fin.last (p.length+0+1)))=a :=
  indexedRight p.toFun (fun _:Fin 1=>a) (zeroIdx 0)
set_option linter.unusedVariables false in
theorem lastCons (p:RelSeries r) (a:α) (h:(a,p.toFun (zeroIdx p.length))∈r) :
    appendNative (fun _:Fin 1=>a) p.toFun (Fin.cast (finLengthCast 0 p.length) (Fin.last (0+p.length+1)))=p.last := by
  have e:Fin.cast (finLengthCast 0 p.length) (Fin.last (0+p.length+1))=Fin.natAdd 1 (Fin.last p.length):=by
    apply Fin.ext
    exact (congrArg Nat.succ (Nat.zero_add p.length)).trans (Nat.one_add p.length).symm
  rw [e]
  exact indexedRight (fun _:Fin 1=>a) p.toFun (Fin.last p.length)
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
private theorem memAppendSingleton (l:List α) (a x:α) : x∈l++[a]↔ x∈l∨x=a := by
  induction l with
  | nil=>
    constructor
    · intro h;cases h with
      | head=>exact Or.inr rfl
      | tail _ h=>cases h
    · intro h;cases h with
      | inl h=>cases h
      | inr e=>exact e ▸ List.Mem.head _
  | cons y l ih=>
    constructor
    · intro h;cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>
        cases ih.mp h with
        | inl h=>exact Or.inl (List.Mem.tail _ h)
        | inr e=>exact Or.inr e
    · intro h
      cases h with
      | inl h=>
        cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr e=>exact List.Mem.tail _ (ih.mpr (Or.inr e))
set_option linter.unusedVariables false in
theorem memSnoc {p:RelSeries r} {newLast:α} {rel:(p.last,newLast)∈r} {x:α} :
    (∃ i:Fin ((p.length+0+1)+1),appendNative p.toFun (fun _:Fin 1=>newLast) (Fin.cast (finLengthCast p.length 0) i)=x)
    ↔ (∃ i:Fin (p.length+1),p.toFun i=x)∨x=newLast := by
  have e:=listSnoc p newLast rel
  exact (memFn _ _ x).symm.trans ((show x∈List.ofFn (fun i:Fin ((p.length+0+1)+1)=>appendNative p.toFun (fun _:Fin 1=>newLast) (Fin.cast (finLengthCast p.length 0) i))↔x∈List.ofFn p.toFun++[newLast] from by rw [e]).trans ((memAppendSingleton _ _ _).trans ⟨fun h=>h.elim (fun h=>Or.inl ((memFn _ _ _).mp h)) Or.inr,fun h=>h.elim (fun h=>Or.inl ((memFn _ _ _).mpr h)) Or.inr⟩))
set_option linter.unusedVariables false in
theorem lastSnocPrime (p:RelSeries r) (a:α) (h:(p.last,a)∈r) :
    appendNative p.toFun (fun _:Fin 1=>a) (Fin.cast (finLengthCast p.length 0) (Fin.last (p.length+1)))=a :=
  lastSnoc p a h
end Peanlib.CloudRelSeriesConcatIndex
#print axioms Peanlib.CloudRelSeriesConcatIndex.appLeft
#print axioms Peanlib.CloudRelSeriesConcatIndex.appRight

#print axioms Peanlib.CloudRelSeriesConcatIndex.headApp
#print axioms Peanlib.CloudRelSeriesConcatIndex.lastApp
#print axioms Peanlib.CloudRelSeriesConcatIndex.consIndex
#print axioms Peanlib.CloudRelSeriesConcatIndex.snocIndex
#print axioms Peanlib.CloudRelSeriesConcatIndex.snocIndexCast
#print axioms Peanlib.CloudRelSeriesConcatIndex.headSnoc
#print axioms Peanlib.CloudRelSeriesConcatIndex.lastSnoc
#print axioms Peanlib.CloudRelSeriesConcatIndex.lastCons

#print axioms Peanlib.CloudRelSeriesConcatIndex.memSnoc

#print axioms Peanlib.CloudRelSeriesConcatIndex.lastSnocPrime
