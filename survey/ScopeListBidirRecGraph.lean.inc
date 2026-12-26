namespace Peanlib.ScopeListSum
universe u v
def bidirStepCF {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive []) (single:∀ a,motive [a])
    (step:∀ a l b,motive l→motive (a::(l++[b]))) (l:List α) (rec:∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y l→motive y) : motive l :=
  List.casesOn (motive:=fun x:List α=>(∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y x→motive y)→motive x) l
    (fun _=>nil)
    (fun a t=>List.casesOn (motive:=fun t:List α=>(∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y (a::t)→motive y)→motive (a::t)) t
      (fun _=>single a)
      (fun b t rec=>List.dropLast_concat_getLast (List.cons_ne_nil b t) ▸ step a (b::t).dropLast ((b::t).getLast (List.cons_ne_nil b t)) (rec (b::t).dropLast (depDropTwoDecreasePA shift zero a b t)))) rec
theorem bidirFuelStablePA {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive []) (single:∀ a,motive [a])
    (step:∀ a l b,motive l→motive (a::(l++[b]))) (n:Nat) : ∀ (l:List α) (hn:l.length<n) (m:Nat) (hm:l.length<m),
    WellFounded.Nat.fix.go (fun l:List α=>l.length) (bidirStepCF shift zero nil single step) n l hn=
    WellFounded.Nat.fix.go (fun l:List α=>l.length) (bidirStepCF shift zero nil single step) m l hm := by
  induction n with
  | zero=>intro l hn;exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih=>
    intro l hn m hm
    cases m with
    | zero=>exact False.elim (Nat.not_lt_zero _ hm)
    | succ m=>
      cases l with
      | nil=>rfl
      | cons a t=>
        cases t with
        | nil=>rfl
        | cons b t=>
          have hp: (b::t).dropLast.length<n:=Nat.lt_of_lt_of_le (depDropTwoDecreasePA shift zero a b t) (Nat.le_of_lt_succ hn)
          have hq: (b::t).dropLast.length<m:=Nat.lt_of_lt_of_le (depDropTwoDecreasePA shift zero a b t) (Nat.le_of_lt_succ hm)
          have he:=ih (b::t).dropLast hp m hq
          exact congrArg (fun r=>List.dropLast_concat_getLast (List.cons_ne_nil b t) ▸ step a (b::t).dropLast ((b::t).getLast (List.cons_ne_nil b t)) r) he
theorem bidirRecStepEqCF {α:Type u} {motive:List α→Sort v} (step:∀ a l b,motive l→motive (a::(l++[b]))) (a:α) (fuel:Nat)
    (rec:∀ l:List α,l.length<fuel→motive l) (p q:List α) (x y:α) (hp:p.length<fuel) (hq:q.length<fuel) (e:p=q) (eab:x=y)
    (eall:p++[x]=q++[y]) : (eall ▸ step a p x (rec p hp))=step a q y (rec q hq) := by cases e;cases eab;rfl
theorem bidirConcatPA {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive []) (single:∀ a,motive [a])
    (step:∀ a l b,motive l→motive (a::(l++[b]))) (a:α) (l:List α) (b:α) :
    bidirRecCF shift zero nil single step (a::(l++[b]))=step a l b (bidirRecCF shift zero nil single step l) := by
  let h:=fun l:List α=>l.length
  let F:=bidirStepCF shift zero nil single step
  have el:h (a::(l++[b]))=l.length+2:=congrArg Nat.succ (depLengthConcatCF l b)
  have hbig:h (a::(l++[b]))<l.length+3:=by rw [el];exact Nat.lt_succ_self _
  have hmed:h l<l.length+2:=Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  have hsmall:h l<l.length+1:=Nat.lt_succ_self _
  have e1:bidirRecCF shift zero nil single step (a::(l++[b]))=WellFounded.Nat.fix.go h F (l.length+3) (a::(l++[b])) hbig:=
    depGoFuelCF h F _ _ _ _ _ ((depEagerCF _).trans (congrArg (fun k=>k+1) el))
  have e2:bidirRecCF shift zero nil single step l=WellFounded.Nat.fix.go h F (l.length+1) l hsmall:=depGoFuelCF h F _ _ _ _ _ (depEagerCF _)
  have est:=bidirFuelStablePA shift zero nil single step (l.length+2) l hmed (l.length+1) hsmall
  rw [e1,e2,←est]
  have ht:(l++[b])≠[]:=by cases l <;> intro e <;> exact nomatch e
  have hp:(l++[b]).dropLast.length<l.length+2:=by rw [depDropConcatCF];exact hmed
  have et:=bidirRecStepEqCF step a (l.length+2) (WellFounded.Nat.fix.go h F (l.length+2)) (l++[b]).dropLast l ((l++[b]).getLast ht) b hp hmed (depDropConcatCF l b) (depGetLastConcatCF l b ht) (List.dropLast_concat_getLast ht)
  cases l <;> exact et
end Peanlib.ScopeListSum
