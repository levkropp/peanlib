namespace Peanlib.WalkIndex
open SimpleGraph SimpleGraph.Walk Peanlib.Compare Peanlib.FunctionIterate Peanlib.WalkLength
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem subC (c:Cert) : SC := fun hn=>c (fun p _=>p hn)
theorem arithC (c:Cert) : C := baseC (subC c)
theorem minLeftPA (c:Cert) {a b:Nat} (h:a≤b) : min a b=a :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law a b (min a b) ((nminIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))
theorem minRightPA (c:Cert) {a b:Nat} (h:b≤a) : min a b=b :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law a b (min a b) ((nminIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))
theorem minSuccPA (c:Cert) (a b:Nat) : min a.succ b.succ=(min a b).succ := by
  cases Nat.le_total a b with
  | inl h=>exact (minLeftPA c (Nat.succ_le_succ h)).trans (congrArg Nat.succ (minLeftPA c h)).symm
  | inr h=>exact (minRightPA c (Nat.succ_le_succ h)).trans (congrArg Nat.succ (minRightPA c h)).symm
theorem addCancelCF (c:Cert) (n a b:Nat) (h:n+a=n+b) : a=b := by
  induction n with
  | zero=>exact (addLeftZeroPA (arithC c) a).symm.trans (h.trans (addLeftZeroPA (arithC c) b))
  | succ n ih=>
    apply ih
    exact Nat.succ.inj ((addLeftStepPA (arithC c) n a).symm.trans (h.trans (addLeftStepPA (arithC c) n b)))
theorem subSuccPA (c:Cert) (a b:Nat) : a.succ-b.succ=a-b := by
  cases Nat.le_total a b with
  | inl h=>exact (itSubZeroPA (subC c) (Nat.succ_le_succ h)).trans (itSubZeroPA (subC c) h).symm
  | inr h=>
    apply addCancelCF c b.succ
    exact (itSubAddPA (subC c) (Nat.succ_le_succ h)).trans ((addLeftStepPA (arithC c) b (a-b)).trans (congrArg Nat.succ (itSubAddPA (subC c) h))).symm
theorem walkDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).length=p.length-n := by
  induction p generalizing n with
  | nil=>exact (itSubZeroPA (subC c) (Nat.zero_le n)).symm
  | cons h p ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact (ih n).trans (subSuccPA c p.length n).symm
theorem walkTakeLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).length=min n p.length := by
  induction p generalizing n with
  | nil=>exact (minRightPA c (Nat.zero_le n)).symm
  | cons h p ih=>
    cases n with
    | zero=>exact (minLeftPA c (Nat.zero_le _)).symm
    | succ n=>exact (congrArg Nat.succ (ih n)).trans (minSuccPA c n p.length).symm
theorem walkEndpointSubPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat)
    (h:p.length-i=0) : p.getVert i=v := by
  induction p generalizing i with
  | nil=>rfl
  | cons adj p ih=>
    cases i with
    | zero=>nomatch h
    | succ i=>exact ih i ((subSuccPA c p.length i).symm.trans h)
theorem walkEndpointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:p.length≤i) : p.getVert i=v :=
  walkEndpointSubPA c p i (itSubZeroPA (subC c) h)
theorem walkAppendVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) (i:Nat) :
    (p.append q).getVert i=if i<p.length then p.getVert i else q.getVert (i-p.length) := by
  induction p generalizing i with
  | nil=>
    change q.getVert i=if i<0 then _ else q.getVert (i-0)
    rw [if_neg (Nat.not_lt_zero i)]
    rfl
  | cons h p ih=>
    cases i with
    | zero=>
      change _=if 0<p.length.succ then _ else _
      rw [if_pos (Nat.zero_lt_succ _)]
      rfl
    | succ i=>
      change (p.append q).getVert i=if i.succ<p.length.succ then p.getVert i else q.getVert (i.succ-p.length.succ)
      rw [ih q i,subSuccPA c i p.length]
      by_cases h:i<p.length
      · rw [if_pos h,if_pos (Nat.succ_lt_succ h)]
      · rw [if_neg h,if_neg (fun hh=>h (Nat.lt_of_succ_lt_succ hh))]
theorem walkDropVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n m:Nat) :
    (p.drop n).getVert m=p.getVert (n+m) := by
  induction p generalizing n with
  | nil=>rfl
  | cons h p ih=>
    cases n with
    | zero=>
      rw [addLeftZeroPA (arithC c) m]
      rfl
    | succ n=>
      rw [addLeftStepPA (arithC c) n m]
      exact ih n
theorem walkTakeVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n m:Nat) :
    (p.take n).getVert m=p.getVert (min n m) := by
  induction p generalizing n m with
  | nil=>rfl
  | cons h p ih=>
    cases n with
    | zero=>
      rw [minLeftPA c (Nat.zero_le m)]
      rfl
    | succ n=>
      cases m with
      | zero=>rw [minRightPA c (Nat.zero_le (n+1))];rfl
      | succ m=>
        rw [minSuccPA c n m]
        exact ih n m
end Peanlib.WalkIndex
