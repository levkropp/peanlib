namespace Peanlib.ScopeListSum

abbrev MultiFac := Peanlib.Compare.facNat
abbrev MultiChoose := Peanlib.Compare.chooseNat
abbrev MultiFactGraph := Peanlib.Compare.nFac
abbrev MultiChooseGraph := Peanlib.Compare.nChoose
abbrev MultiFactTotal := ∀ n : Nat,NEx (MultiFactGraph n)
abbrev MultiChooseTotal := ∀ n k : Nat,NEx (MultiChooseGraph n k)
abbrev MultiStepGraph (a b c d e f g h n : Nat) := ∀ i x ss pp mm ff cc : Nat,
  NLt i n→Cell a b i x→Cell c d i ss→Cell e f i pp→Cell g h i mm→MultiFactGraph x ff→MultiChooseGraph (ss+x) x cc→
    NPair (Cell c d (i+1) (ss+x)) (NPair (Cell e f (i+1) (ff*pp)) (Cell g h (i+1) (cc*mm)))
abbrev MultiBalanceLaw := ∀ a b c d e f g h n ss pp mm ff : Nat,
  Cell c d 0 0→Cell e f 0 1→Cell g h 0 1→Cell c d n ss→Cell e f n pp→Cell g h n mm→MultiFactGraph ss ff→MultiStepGraph a b c d e f g h n→pp*mm=ff

def multiGet (l : List Nat) (i : Nat) : Nat := (multiGetOpt l i).getD 0

def multiSupportIndices (l : List Nat) : List Nat := (List.range l.length).filter (fun i=>decide (multiGet l i≠0))
def multiSupportValues (l : List Nat) : List Nat := (multiSupportIndices l).map (fun i=>multiGet l i)
def cleanListMulti (l : List Nat) : Nat := MultiFac (sumNat (multiSupportValues l))/prodNat ((multiSupportIndices l).map (fun i=>MultiFac (multiGet l i)))

theorem multiRangeZeroCons (n : Nat) : List.range (n+1)=0::(List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (factRangeSnoc (n+1)).trans ((congrArg (·++[n+1]) ih).trans
      ((congrArg (List.cons 0) (factRangeMapAppend Nat.succ (List.range n) [n]).symm).trans (congrArg (fun t=>0::t.map Nat.succ) (factRangeSnoc n).symm)))

theorem multiFilterMap (f : Nat→Nat) (p : Nat→Bool) (l : List Nat) : (l.map f).filter p=(l.filter (fun i=>p (f i))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((f a)::l.map f).filter p=((a::l).filter (fun i=>p (f i))).map f
    rw [Peanlib.Compare.filteredHead,Peanlib.Compare.filteredHead]
    by_cases h : p (f a)=true
    · rw [if_pos h,if_pos h]; exact congrArg (List.cons (f a)) ih
    · rw [if_neg h,if_neg h]; exact ih

theorem multiSupportIndicesCons (a : Nat) (l : List Nat) : multiSupportIndices (a::l)=if a=0 then (multiSupportIndices l).map Nat.succ else 0::(multiSupportIndices l).map Nat.succ := by
  unfold multiSupportIndices
  change ((List.range (l.length+1)).filter (fun i=>decide (multiGet (a::l) i≠0)))=(if a=0 then ((List.range l.length).filter (fun i=>decide (multiGet l i≠0))).map Nat.succ else 0::((List.range l.length).filter (fun i=>decide (multiGet l i≠0))).map Nat.succ)
  rw [multiRangeZeroCons,Peanlib.Compare.filteredHead,multiFilterMap]
  change (if decide (a≠0)=true then 0::((List.range l.length).filter (fun i=>decide (multiGet l i≠0))).map Nat.succ else ((List.range l.length).filter (fun i=>decide (multiGet l i≠0))).map Nat.succ)=_
  by_cases h : a=0
  · have q : ¬decide (a≠0)=true := fun v=>(of_decide_eq_true v) h
    rw [if_neg q,if_pos h]
  · have q : decide (a≠0)=true := decide_eq_true h
    rw [if_pos q,if_neg h]

theorem multiSupportValuesCons (a : Nat) (l : List Nat) : multiSupportValues (a::l)=if a=0 then multiSupportValues l else a::multiSupportValues l := by
  unfold multiSupportValues
  rw [multiSupportIndicesCons]
  by_cases h : a=0
  · rw [if_pos h,if_pos h,factRangeMapComp]; rfl
  · rw [if_neg h,if_neg h]
    change a::(((multiSupportIndices l).map Nat.succ).map (fun i=>multiGet (a::l) i))=a::(multiSupportIndices l).map (fun i=>multiGet l i)
    rw [factRangeMapComp]; rfl

theorem multiSupportSum (l : List Nat) : sumNat (multiSupportValues l)=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [multiSupportValuesCons]
    by_cases h : a=0
    · rw [if_pos h]
      exact ih.trans ((congrArg (·+sumNat l) h).trans (Nat.zero_add _)).symm
    · rw [if_neg h]; exact congrArg (a+·) ih

theorem multiSupportProd (l : List Nat) : prodNat ((multiSupportValues l).map MultiFac)=prodNat (l.map MultiFac) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [multiSupportValuesCons]
    by_cases h : a=0
    · rw [if_pos h]; subst a
      exact ih.trans (Nat.one_mul _).symm
    · rw [if_neg h]; exact congrArg (MultiFac a*·) ih

theorem multiClosedForm (l : List Nat) : cleanListMulti l=MultiFac (sumNat l)/prodNat (l.map MultiFac) := by
  have den : prodNat ((multiSupportIndices l).map (fun i=>MultiFac (multiGet l i)))=prodNat (l.map MultiFac) :=
    (congrArg prodNat (factRangeMapComp (fun i=>multiGet l i) MultiFac (multiSupportIndices l)).symm).trans (multiSupportProd l)
  exact congrArg₂ Nat.div (congrArg MultiFac (multiSupportSum l)) den

def cleanListMultiRec : List Nat→Nat
  | [] => 1
  | a::l => MultiChoose (sumNat l+a) a*cleanListMultiRec l

abbrev MultiState := Nat×Nat×Nat
abbrev multiInitial : MultiState := (0,1,1)
def multiNext (st : MultiState) (a : Nat) : MultiState := (st.1+a,MultiFac a*st.2.1,MultiChoose (st.1+a) a*st.2.2)
def multiScan (l : List Nat) (init : MultiState) : Nat→MultiState
  | 0 => init
  | i+1 => multiNext (multiScan l init i) (readNat l i)

theorem multiScanPrefix (l r : List Nat) (v : MultiState) (i : Nat) (h : i≤l.length) : multiScan (l++r) v i=multiScan l v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' : i<l.length := h
    exact (congrArg (fun t=>multiNext t (readNat (l++r) i)) (ih (Nat.le_of_lt h'))).trans (congrArg (multiNext (multiScan l v i)) (readAppendLeft l r i h'))

theorem multiRevScanEnd (l : List Nat) (v : MultiState) : multiScan l.reverse v l.length=l.foldr (fun a st=>multiNext st a) v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons]
    change multiNext (multiScan (l.reverse++[a]) v l.length) (readNat (l.reverse++[a]) l.length)=multiNext (l.foldr (fun a st=>multiNext st a) v) a
    have h : l.length≤l.reverse.length := (reverseLen l).symm ▸ Nat.le_refl l.length
    have p := multiScanPrefix l.reverse [a] v l.length h
    have q : readNat (l.reverse++[a]) l.length=a := reverseLen l ▸ readAppendLast l.reverse a
    exact (congrArg (fun t=>multiNext t (readNat (l.reverse++[a]) l.length)) (p.trans ih)).trans (congrArg (multiNext (l.foldr (fun a st=>multiNext st a) v)) q)

theorem multiFoldState (l : List Nat) : l.foldr (fun a st=>multiNext st a) multiInitial=(sumNat l,prodNat (l.map MultiFac),cleanListMultiRec l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change multiNext (l.foldr (fun a st=>multiNext st a) multiInitial) a=(a+sumNat l,MultiFac a*prodNat (l.map MultiFac),MultiChoose (sumNat l+a) a*cleanListMultiRec l)
    rw [ih]
    exact congrArg (fun x=>(x,MultiFac a*prodNat (l.map MultiFac),MultiChoose (sumNat l+a) a*cleanListMultiRec l)) (Nat.add_comm _ _)

theorem multiTraceValue (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (l : List Nat) : prodNat (l.map MultiFac)*cleanListMultiRec l=MultiFac (sumNat l) := by
  apply Decidable.byContradiction
  intro bad
  let v := l.reverse
  let st := multiScan v multiInitial
  apply tableExists app (readNat v) (l.length+1)
  intro a ar
  apply ar
  intro b tb
  apply tableExists app (fun i=>(st i).1) (l.length+1)
  intro c cr
  apply cr
  intro d ts
  apply tableExists app (fun i=>(st i).2.1) (l.length+1)
  intro e er
  apply er
  intro f tp
  apply tableExists app (fun i=>(st i).2.2) (l.length+1)
  intro g gr
  apply gr
  intro h tm
  have step : MultiStepGraph a b c d e f g h l.length := by
    intro i x ss pp mm ff cc hi hx hs hp hm hf hc
    have il := (nLtIff _ _).mp hi
    have hi' := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have next := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    have ex := cellUnique hx (tb i hi')
    have es := cellUnique hs (ts i hi')
    have ep := cellUnique hp (tp i hi')
    have em := cellUnique hm (tm i hi')
    have ef := (Peanlib.Compare.nFactorialIff facTotal x ff).mp hf
    have ec := (Peanlib.Compare.nChooseIff facTotal (ss+x) x cc).mp hc
    have ef' := ef.trans (congrArg MultiFac ex)
    have ec' := ec.trans (congrArg₂ MultiChoose (congrArg₂ Nat.add es ex) ex)
    have sumNext : Cell c d (i+1) (ss+x) := Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ Nat.add es ex)) (ts (i+1) next)
    have prodNext : Cell e f (i+1) (ff*pp) := Eq.mpr (congrArg (Cell e f (i+1)) (congrArg₂ Nat.mul ef' ep)) (tp (i+1) next)
    have multiNextCell : Cell g h (i+1) (cc*mm) := Eq.mpr (congrArg (Cell g h (i+1)) (congrArg₂ Nat.mul ec' em)) (tm (i+1) next)
    exact fun no=>no sumNext (fun no'=>no' prodNext multiNextCell)
  have fin : st l.length=(sumNat l,prodNat (l.map MultiFac),cleanListMultiRec l) := (multiRevScanEnd l _).trans (multiFoldState l)
  have eq := balance a b c d e f g h l.length _ _ _ _ (firstCell ts) (firstCell tp) (firstCell tm) (lastCell ts) (lastCell tp) (lastCell tm)
    ((Peanlib.Compare.nFactorialIff facTotal (st l.length).1 _).mpr rfl) step
  exact bad (Eq.mp (congrArg (fun s : MultiState=>s.2.1*s.2.2=MultiFac s.1) fin) eq)

theorem multiFacPosProd (l : List Nat) : 0<prodNat (l.map MultiFac) := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons a l ih => exact Nat.mul_pos (Peanlib.Compare.facPos a) ih

theorem multiQuotValue (n d q : Nat) (hd : 0<d) (e : n=d*q) : n/d=q := by
  apply Eq.symm
  apply (Peanlib.Compare.ndivIff n d q).mp
  intro rej
  apply rej
  · intro dz; exact False.elim (Nat.ne_of_gt hd dz)
  · intro h no
    apply no 0
    intro bad
    exact bad ((Peanlib.Compare.nltIff 0 d).mpr hd) ((Nat.add_zero _).trans e.symm)

theorem multiListRecValue (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (l : List Nat) : cleanListMulti l=cleanListMultiRec l :=
  (multiClosedForm l).trans (multiQuotValue _ _ _ (multiFacPosProd l) (multiTraceValue app facTotal balance l).symm)

theorem multiListConsValue (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (x : Nat) (l : List Nat) :
    cleanListMulti (x::l)=MultiChoose (x+sumNat l) x*cleanListMulti l :=
  (multiListRecValue app facTotal balance (x::l)).trans (congrArg₂ Nat.mul (congrArg (fun s=>MultiChoose s x) (Nat.add_comm _ _)) (multiListRecValue app facTotal balance l).symm)
end Peanlib.ScopeListSum
