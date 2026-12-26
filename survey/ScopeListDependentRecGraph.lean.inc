namespace Peanlib.ScopeListSum
universe u v
theorem depDropLastLenCF {α:Type u} (l:List α) : l.dropLast.length=l.length-1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases l with
    | nil=>rfl
    | cons b t=>exact congrArg Nat.succ ih
theorem depDropDecreasePA {α:Type u} (shift:VecShift) (zero:VecZero) (a:α) (l:List α) : (a::l).dropLast.length<(a::l).length := by
  rw [depDropLastLenCF]
  induction l with
  | nil=>exact (nLtIff _ _).mp (zero 0)
  | cons b t ih=>exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr ih))
theorem depDropTwoDecreasePA {α:Type u} (shift:VecShift) (zero:VecZero) (a b:α) (l:List α) : (b::l).dropLast.length<(a::b::l).length :=
  Nat.lt_trans (depDropDecreasePA shift zero b l) (Nat.lt_succ_self _)
def reverseRecStepCF {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive [])
    (step:∀ l a,motive l→motive (l++[a])) (l:List α) (rec:∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y l→motive y) : motive l :=
  List.casesOn (motive:=fun x:List α=>(∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y x→motive y)→motive x) l
    (fun _=>nil)
    (fun a t rec=>List.dropLast_concat_getLast (List.cons_ne_nil a t) ▸ step (a::t).dropLast ((a::t).getLast (List.cons_ne_nil a t)) (rec (a::t).dropLast (depDropDecreasePA shift zero a t))) rec
noncomputable def reverseRecCF {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive [])
    (step:∀ l a,motive l→motive (l++[a])) (l:List α) : motive l :=
  WellFounded.Nat.fix (fun l:List α=>l.length) (reverseRecStepCF shift zero nil step) l
noncomputable def bidirRecCF {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive []) (single:∀ a,motive [a])
    (step:∀ a l b,motive l→motive (a::(l++[b]))) (l:List α) : motive l :=
  WellFounded.Nat.fix (fun l:List α=>l.length) (fun l rec=>
    List.casesOn (motive:=fun x:List α=>(∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y x→motive y)→motive x) l
      (fun _=>nil)
      (fun a t=>List.casesOn (motive:=fun t:List α=>(∀ y:List α,InvImage (fun x1 x2=>x1<x2) (fun x:List α=>x.length) y (a::t)→motive y)→motive (a::t)) t
        (fun _=>single a)
        (fun b t rec=>List.dropLast_concat_getLast (List.cons_ne_nil b t) ▸ step a (b::t).dropLast ((b::t).getLast (List.cons_ne_nil b t)) (rec (b::t).dropLast (depDropTwoDecreasePA shift zero a b t)))) rec) l
theorem depDropConcatCF {α:Type u} (l:List α) (a:α) : (l++[a]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases l with
    | nil=>rfl
    | cons c l=>exact congrArg (List.cons b) ih
theorem depGetLastConcatCF {α:Type u} (l:List α) (a:α) (h:l++[a]≠[]) : (l++[a]).getLast h=a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases l with
    | nil=>rfl
    | cons c l=>exact ih (fun e=>nomatch e)
theorem depEagerCF (n:Nat) : WellFounded.Nat.eager n=n := by
  unfold WellFounded.Nat.eager
  split <;> rfl
theorem depLengthConcatCF {α:Type u} (l:List α) (a:α) : (l++[a]).length=l.length+1 := by
  induction l with
  | nil=>rfl
  | cons b t ih=>exact congrArg Nat.succ ih
theorem depGoFuelCF {α:Type u} {motive:α→Sort v} (h:α→Nat) (F:∀ x,(∀ y,InvImage (fun x1 x2=>x1<x2) h y x→motive y)→motive x) (a b:Nat) (x:α) (ha:h x<a) (hb:h x<b) (e:a=b) :
    WellFounded.Nat.fix.go h F a x ha=WellFounded.Nat.fix.go h F b x hb := by cases e;rfl
theorem depStepCongrCF {α:Type u} {motive:List α→Sort v} (step:∀ l a,motive l→motive (l++[a])) (fuel:Nat)
    (rec:∀ l:List α,l.length<fuel→motive l) (p q:List α) (a b:α) (hp:p.length<fuel) (hq:q.length<fuel) (e:p=q) (eab:a=b)
    (eall:p++[a]=q++[b]) : (eall ▸ step p a (rec p hp))=step q b (rec q hq) := by cases e;cases eab;rfl
theorem reverseRecConcatPA {α:Type u} {motive:List α→Sort v} (shift:VecShift) (zero:VecZero) (nil:motive [])
    (step:∀ l a,motive l→motive (l++[a])) (l:List α) (a:α) : reverseRecCF shift zero nil step (l++[a])=step l a (reverseRecCF shift zero nil step l) := by
  let F:=reverseRecStepCF shift zero nil step
  let h:=fun l:List α=>l.length
  have hbig:h (l++[a])<l.length+2:=by change (l++[a]).length<l.length+2;rw [depLengthConcatCF];exact Nat.lt_succ_self _
  have hsmall:h l<l.length+1:=Nat.lt_succ_self _
  have e1:reverseRecCF shift zero nil step (l++[a])=WellFounded.Nat.fix.go h F (l.length+2) (l++[a]) hbig:=
    depGoFuelCF h F _ _ _ _ _ ((depEagerCF _).trans (congrArg (fun k=>k+1) (depLengthConcatCF l a)))
  have e2:reverseRecCF shift zero nil step l=WellFounded.Nat.fix.go h F (l.length+1) l hsmall:=depGoFuelCF h F _ _ _ _ _ (depEagerCF _)
  rw [e1,e2]
  have ht:(l++[a])≠[]:=by cases l <;> intro e <;> exact nomatch e
  have hp:(l++[a]).dropLast.length<l.length+1:=by rw [depDropConcatCF];exact Nat.lt_succ_self _
  have et:=depStepCongrCF step (l.length+1) (WellFounded.Nat.fix.go h F (l.length+1)) (l++[a]).dropLast l ((l++[a]).getLast ht) a hp hsmall (depDropConcatCF l a) (depGetLastConcatCF l a ht) (List.dropLast_concat_getLast ht)
  cases l <;> exact et
end Peanlib.ScopeListSum
