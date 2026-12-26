namespace Peanlib.ScopeListSum
universe u
abbrev RotCompose := ∀ m i n j r x y,RGraphPA (i+j) m r→RGraphPA (r+n) m x→RGraphPA (i+(n+j)) m y→x=y
abbrev RotPartition := ∀ m r d : Nat,r+d=m→d+r=m
abbrev RotMultiple := ∀ m k x,RGraphPA (m*k) m x→x=0
abbrev RotInverse := ∀ m n r d x,RGraphPA n m r→r+d=m→RGraphPA (n+d) m x→x=0

theorem rotOptNone {α:Type u} (l:List α) (i:Nat) (hi:l.length≤i) : l.rotGetOpt i=none := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem rotExtOpt {α:Type u} (l r:List α) (h:∀ i,l.rotGetOpt i=r.rotGetOpt i) : l=r := by
  induction l generalizing r with
  | nil=>
    cases r with
    | nil=>rfl
    | cons b r=>have e:=h 0; cases e
  | cons a l ih=>
    cases r with
    | nil=>have e:=h 0; cases e
    | cons b r=>
      have e:a=b:=Option.some.inj (h 0)
      have et:l=r:=ih r (fun i=>h (i+1))
      exact (congrArg (fun z=>z::l) e).trans (congrArg (List.cons b) et)

theorem rotLengthPA {α:Type u} (part:RotPartition) (l:List α) (n:Nat) : (l.rotate n).length=l.length := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let q:=(a::l).length
    let r:=n%q
    have h:r≤q:=Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    rw [rotForm,rotAppendLen,rotDropLen,rotTakeLen _ _ h]
    exact part q r (q-r) (addSub h)

theorem rotComposeValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) (n j:Nat) :
    (l.rotate n).rotate j=l.rotate (n+j) := by
  apply rotExtOpt
  intro i
  let m:=l.length
  have hlen:(l.rotate n).length=m:=rotLengthValue l n
  by_cases hi:i<m
  · have hi':i<(l.rotate n).length:=hlen.symm ▸ hi
    have e:=rotGetValue small red wrap (l.rotate n) j i hi'
    rw [hlen] at e
    rw [e,rotGetValue small red wrap l n _ (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)),rotGetValue small red wrap l (n+j) i hi]
    exact congrArg l.rotGetOpt (comp m i n j ((i+j)%m) _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _))
  · have hi':m≤i:=Nat.le_of_not_gt hi
    have h1:((l.rotate n).rotate j).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (l.rotate n) j).trans hlen)) hi'
    have h2:(l.rotate (n+j)).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) (rotLengthValue l (n+j))) hi'
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotRemainderZero {α:Type u} (l:List α) (n:Nat) (h:n%l.length=0) : l.rotate n=l := by
  rw [rotForm,h]
  exact rotAppendNil _

theorem rotMultipleValue {α:Type u} (multiple:RotMultiple) (l:List α) (k:Nat) : l.rotate (l.length*k)=l :=
  rotRemainderZero l _ (multiple l.length k _ (remGraphPA _ _))

theorem rotInverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n:Nat) :
    (l.rotate n).rotate (l.length-n%l.length)=l := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let m:=(a::l).length
    let r:=n%m
    let d:=m-r
    have ed:r+d=m:=addSub (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))
    rw [rotComposeValue small red wrap comp]
    exact rotRemainderZero (a::l) _ (inv m n r d _ (remGraphPA _ _) ed (remGraphPA _ _))

theorem rotInverseReverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n:Nat) :
    (l.rotate (l.length-n%l.length)).rotate n=l := by
  rw [rotComposeValue small red wrap comp,Nat.add_comm,←rotComposeValue small red wrap comp]
  exact rotInverseValue small red wrap comp inv l n

theorem rotInjectiveValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (n:Nat) (l r:List α) (h:l.rotate n=r.rotate n) : l=r := by
  have el:l.length=r.length:=(rotLengthValue l n).symm.trans ((congrArg List.length h).trans (rotLengthValue r n))
  have e:=congrArg (fun l' : List α=>l'.rotate (l.length-n%l.length)) h
  rw [rotInverseValue small red wrap comp inv l n,el,rotInverseValue small red wrap comp inv r n] at e
  exact e

theorem rotEqIffValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (n:Nat) (l r:List α) :
    l.rotate n=r ↔ l=r.rotate (r.length-n%r.length) := by
  constructor
  · intro h
    have el:l.length=r.length:=(rotLengthValue l n).symm.trans (congrArg List.length h)
    rw [←el,←h]
    exact (rotInverseValue small red wrap comp inv l n).symm
  · intro h
    rw [h,rotInverseReverseValue small red wrap comp inv]
end Peanlib.ScopeListSum
