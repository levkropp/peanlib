import CycleRotateExact
namespace Peanlib.CycleRotateGeneralExact
open Peanlib.CycleNextExact Peanlib.CycleModExact Peanlib.CycleRotateExact Peanlib.NatRangeExact Peanlib.LastBoundaryExact Peanlib.FinTableBase
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev ReduceLaw : Prop := ∀ (i n m r x y:Nat), RGraph n m r → RGraph (i+n) m x → RGraph (i+r) m y → x=y
abbrev WrapLaw : Prop := ∀ (m r d i j x:Nat), NLt i m → NLt r m → r+d=m → d+j=i → RGraph (i+r) m x → x=j
abbrev Cert := NPair Peanlib.CycleModExact.Cert (NPair ReduceLaw WrapLaw)
theorem cycleCert (c:Cert) : Peanlib.CycleModExact.Cert := fun no=>c (fun x _=>x no)
theorem reduceMod (c:Cert) (i n m:Nat) (hm:0<m) : (i+n)%m=(i+n%m)%m := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun red _=>no (red i n m _ _ _ (remGraph n m hm) (remGraph (i+n) m hm) (remGraph (i+n%m) m hm))))
theorem wrapMod (c:Cert) (m r d i j:Nat) (hi:i<m) (hr:r<m) (ed:r+d=m) (ej:d+j=i) : (i+r)%m=j := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun _ wrap=>no (wrap m r d i j _ ((nLtIff _ _).mpr hi) ((nLtIff _ _).mpr hr) ed ej (remGraph (i+r) m (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))))
theorem rotLen (c:Cert) {α:Type u} (l:List α) (n:Nat) : (l.rotate n).length=l.length := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let s:=a::l
    let r:=n%s.length
    have hr:r<s.length:=Nat.mod_lt _ (Nat.succ_pos _)
    rw [rotateForm,appendLength,Peanlib.TakeBoundaryExact.dropLen (rangeCert (cycleCert c)),Peanlib.TakeBoundaryExact.takeLen (rangeCert (cycleCert c))]
    change s.length-r+Nat.min r s.length=s.length
    exact (congrArg (Nat.add (s.length-r)) (Nat.min_eq_left (Nat.le_of_lt hr))).trans ((Nat.add_comm _ _).trans (Peanlib.FinTupleRepeat.addSub (Nat.le_of_lt hr)))
theorem readOptDrop {α:Type u} (l:List α) (n i:Nat) :
    readOpt (l.drop n) i=readOpt l (n+i) := by
  induction l generalizing n i with
  | nil=>cases n <;> cases i <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>rw [Nat.zero_add];rfl
    | succ n=>
      change readOpt (l.drop n) i=readOpt (a::l) (n.succ+i)
      rw [Nat.succ_add]
      exact ih n i
theorem readOptTake {α:Type u} (l:List α) (n i:Nat) (h:i<n) :
    readOpt (l.take n) i=readOpt l i := by
  induction l generalizing n i with
  | nil=>cases n <;> cases i <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>cases i with | zero=>rfl | succ i=>exact ih n i (Nat.lt_of_succ_lt_succ h)
theorem rotReadOpt (c:Cert) {α:Type u} (l:List α) (n i:Nat) (hi:i<l.length) :
    readOpt (l.rotate n) i=readOpt l ((i+n)%l.length) := by
  let m:=l.length
  let r:=n%m
  let d:=m-r
  have hr:r<m:=Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have ed:r+d=m:=Peanlib.FinTupleRepeat.addSub (Nat.le_of_lt hr)
  have er:(l.drop r).length=d:=Peanlib.TakeBoundaryExact.dropLen (rangeCert (cycleCert c)) l r
  rw [rotateForm]
  change readOpt (l.drop r++l.take r) i=readOpt l ((i+n)%m)
  rw [reduceMod c i n m (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)]
  change readOpt (l.drop r++l.take r) i=readOpt l ((i+r)%m)
  by_cases h:i<d
  · have hx:i<(l.drop r).length:=er.symm ▸ h
    rw [readOptAppendLeft _ _ i hx,readOptDrop]
    have hsum:i+r<m:=Eq.mp (congrArg (fun z=>i+r<z) ((Nat.add_comm d r).trans ed)) (Nat.add_lt_add_right h r)
    rw [modSmall (cycleCert c) _ _ hsum]
    exact congrArg (readOpt l) (Nat.add_comm r i)
  · have hd : d ≤ i :=Nat.le_of_not_gt h
    let j:=i-d
    have ej:d+j=i:=Peanlib.FinTupleRepeat.addSub hd
    have rem:(i+r)%m=j:=wrapMod c m r d i j hi hr ed ej
    have hj:j<r:=by
      apply Nat.lt_of_not_ge
      intro h
      have hh0 : r+d ≤ d+j :=Eq.mp (congrArg (fun t=>r+d≤t) (Nat.add_comm j d)) (Nat.add_le_add_right h d)
      have hh : m ≤ i :=Eq.mp (congrArg₂ (fun x y=>x≤y) ed ej) hh0
      exact Nat.not_le_of_lt hi hh
    have off:(l.drop r).length+j=i:=(congrArg (fun x=>x+j) er).trans ej
    rw [rem,←off,readOptAppendAt,readOptTake _ _ _ hj]
theorem rotRead (c:Cert) {α:Type u} (l:List α) (n i:Nat) (hi:i<(l.rotate n).length) :
    (l.rotate n).get ⟨i,hi⟩=l.get ⟨(i+n)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ((rotLen c l n) ▸ hi))⟩ :=
  Option.some.inj ((readOptSome _ _ hi).symm.trans ((rotReadOpt c l n i ((rotLen c l n) ▸ hi)).trans (readOptSome l _ _)))
theorem rotateMemPlain {α:Type u} (l:List α) (n:Nat) (a:α) (h:a∈l) : a∈l.rotate n := by
  let r:=n%l.length
  have hh:a∈l.take r++l.drop r:=Eq.mp (congrArg (fun l=>a∈l) (takeDropAppend l r).symm) h
  have hm:a∈l.drop r++l.take r:=(memAppendCase (l.take r) (l.drop r) hh).elim (fun hx=>memAppendRight _ hx) (fun hx=>memAppendLeft _ hx)
  exact Eq.mp (congrArg (fun l=>a∈l) (rotateForm l n).symm) hm
theorem rotatedMemPlain {α:Type u} {l r:List α} (h:l ~r r) {a:α} (ha:a∈l) : a∈r := by
  obtain ⟨n,e⟩:=h
  exact Eq.mp (congrArg (fun l=>a∈l) e) (rotateMemPlain l n a ha)
theorem modShiftComm (c:Cert) (i n s m:Nat) (hm:0<m) :
    ((i+n)%m+s)%m=((i+s)%m+n)%m := calc
      ((i+n)%m+s)%m = (s+(i+n)%m)%m := congrArg (fun x=>x%m) (Nat.add_comm _ _)
      _ = (s+(i+n))%m := (reduceMod c s (i+n) m hm).symm
      _ = (n+(i+s))%m := congrArg (fun x=>x%m) ((Nat.add_assoc s i n).symm.trans ((congrArg (fun x=>x+n) (Nat.add_comm s i)).trans (Nat.add_comm (i+s) n)))
      _ = (n+(i+s)%m)%m := reduceMod c n (i+s) m hm
      _ = ((i+s)%m+n)%m := congrArg (fun x=>x%m) (Nat.add_comm _ _)
theorem rotatedNext (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (h:l ~r r) (hn:l.Nodup)
    (a:α) (ha:a∈l) : l.next a ha=r.next a (rotatedMemPlain h ha) := by
  obtain ⟨n,e⟩:=h
  subst r
  let r:=l.rotate n
  let ha':a∈r:=rotateMemPlain l n a ha
  let i:=r.idxOf a
  have hi':i<r.length:=idxBound (rangeCert (cycleCert c)) a r ha'
  have el:r.length=l.length:=rotLen c l n
  have hi:i<l.length:=el ▸ hi'
  let j:=(i+n)%l.length
  have hm:0<l.length:=lengthPos ha
  have hj:j<l.length:=Nat.mod_lt _ hm
  have er:r.get ⟨i,hi'⟩=l.get ⟨j,hj⟩:=rotRead c l n i hi'
  have ea:l.get ⟨j,hj⟩=a:=er.symm.trans (idxRead (rangeCert (cycleCert c)) a r ha')
  have ej:l.idxOf a=j:=(congrArg (fun a=>l.idxOf a) ea.symm).trans (idxGet (rangeCert (cycleCert c)) l hn j hj)
  let t:=(i+1)%r.length
  have ht:t<r.length:=Nat.mod_lt _ (lengthPos ha')
  have H1:l.next a ha=l.get ⟨(j+1)%l.length,Nat.mod_lt _ hm⟩:=
    (nextIndex (cycleCert c) a l ha).trans (getEqIndex l _ _ (congrArg (fun z=>(z+1)%l.length) ej))
  have H2:r.next a ha'=l.get ⟨(t+n)%l.length,Nat.mod_lt _ hm⟩:=
    (nextIndex (cycleCert c) a r ha').trans (rotRead c l n t ht)
  have E:(j+1)%l.length=(t+n)%l.length:= (modShiftComm c i n 1 l.length hm).trans (congrArg (fun m=>((i+1)%m+n)%l.length) el.symm)
  exact H1.trans ((getEqIndex l _ _ E).trans H2.symm)
theorem rotatedPrev (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) (h:l ~r r) (hn:l.Nodup)
    (a:α) (ha:a∈l) : prevCF l a ha=prevCF r a (rotatedMemPlain h ha) := by
  obtain ⟨n,e⟩:=h
  subst r
  let r:=l.rotate n
  let ha':a∈r:=rotateMemPlain l n a ha
  let i:=r.idxOf a
  have hi':i<r.length:=idxBound (rangeCert (cycleCert c)) a r ha'
  have el:r.length=l.length:=rotLen c l n
  have hi:i<l.length:=el ▸ hi'
  let j:=(i+n)%l.length
  have hm:0<l.length:=lengthPos ha
  have hj:j<l.length:=Nat.mod_lt _ hm
  have er:r.get ⟨i,hi'⟩=l.get ⟨j,hj⟩:=rotRead c l n i hi'
  have ea:l.get ⟨j,hj⟩=a:=er.symm.trans (idxRead (rangeCert (cycleCert c)) a r ha')
  have ej:l.idxOf a=j:=(congrArg (fun a=>l.idxOf a) ea.symm).trans (idxGet (rangeCert (cycleCert c)) l hn j hj)
  let t:=(i+(r.length-1))%r.length
  have ht:t<r.length:=Nat.mod_lt _ (lengthPos ha')
  have H1:prevCF l a ha=l.get ⟨(j+(l.length-1))%l.length,Nat.mod_lt _ hm⟩:=
    (prevIndex (cycleCert c) a l ha).trans (getEqIndex l _ _ (congrArg (fun z=>(z+(l.length-1))%l.length) ej))
  have H2:prevCF r a ha'=l.get ⟨(t+n)%l.length,Nat.mod_lt _ hm⟩:=
    (prevIndex (cycleCert c) a r ha').trans (rotRead c l n t ht)
  have E:(j+(l.length-1))%l.length=(t+n)%l.length:=(modShiftComm c i n (l.length-1) l.length hm).trans (congrArg (fun m=>((i+(m-1))%m+n)%l.length) el.symm)
  exact H1.trans ((getEqIndex l _ _ E).trans H2.symm)
end Peanlib.CycleRotateGeneralExact
#print axioms Peanlib.CycleRotateGeneralExact.reduceMod
#print axioms Peanlib.CycleRotateGeneralExact.wrapMod
#print axioms Peanlib.CycleRotateGeneralExact.rotLen
#print axioms Peanlib.CycleRotateGeneralExact.rotReadOpt
#print axioms Peanlib.CycleRotateGeneralExact.rotRead
#print axioms Peanlib.CycleRotateGeneralExact.rotateMemPlain
#print axioms Peanlib.CycleRotateGeneralExact.rotatedMemPlain
#print axioms Peanlib.CycleRotateGeneralExact.modShiftComm
#print axioms Peanlib.CycleRotateGeneralExact.rotatedNext
#print axioms Peanlib.CycleRotateGeneralExact.rotatedPrev
