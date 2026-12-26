namespace Peanlib.ScopeListSum
open DyckStep

def dyckSearchFrom (p:Nat→Bool) : Nat→Nat→Nat
 | a,0=>a
 | a,n+1=>bif p a then a else dyckSearchFrom p (a+1) n

structure DyckSearchSpec (p:Nat→Bool) (a n k:Nat) : Prop where
  low : a≤k
  high : k≤a+n
  miss : ∀ i,a≤i→i<k→p i=false
  hit : k<a+n→p k=true

theorem dyckSearchSpec (p:Nat→Bool) (a n:Nat) : DyckSearchSpec p a n (dyckSearchFrom p a n) := by
  induction n generalizing a with
  | zero =>
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun i hi hk=>False.elim (Nat.not_lt_of_ge hi hk),fun h=>False.elim (Nat.lt_irrefl _ h)⟩
  | succ n ih =>
    cases hp:p a with
    | true =>
      change DyckSearchSpec p a (n+1) (bif p a then a else dyckSearchFrom p (a+1) n)
      rw [hp]
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _,fun i hi hk=>False.elim (Nat.not_lt_of_ge hi hk),fun _=>hp⟩
    | false =>
      change DyckSearchSpec p a (n+1) (bif p a then a else dyckSearchFrom p (a+1) n)
      rw [hp]
      have h:=ih (a+1)
      have e : a+1+n=a+(n+1) := (Nat.add_assoc _ _ _).trans (congrArg (a+·) (Nat.add_comm 1 n))
      refine ⟨Nat.le_trans (Nat.le_succ _) h.low,Eq.mp (congrArg (dyckSearchFrom p (a+1) n≤·) e) h.high,?_,fun k=>h.hit (Eq.mpr (congrArg (Nat.lt (dyckSearchFrom p (a+1) n)) e) k)⟩
      intro i hi hk
      by_cases eq:i=a
      · exact eq.symm ▸ hp
      · exact h.miss i (Nat.lt_of_le_of_ne hi (fun e=>eq e.symm)) hk

theorem dyckRangeSnoc (a n : Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a::List.range' (a+1) (n+1)=(a::List.range' (a+1) n)++[a+(n+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) n++[t]) ((Nat.add_assoc _ _ _).trans (congrArg (a+·) (Nat.add_comm _ _)))))

theorem dyckRangeLoopAppend (k:Nat) (l:List Nat) : List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e:=dyckRangeSnoc 0 k
    have eq:=e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    rw [ih,eq]
    induction (List.range' 0 k) with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih

theorem dyckRangeRange' (k:Nat) : List.range k=List.range' 0 k := (dyckRangeLoopAppend k []).trans (by induction (List.range' 0 k) with | nil => rfl | cons a l ih => exact congrArg (List.cons a) ih)

theorem dyckFindIdxGo (p:Nat→Bool) (a n:Nat) : List.findIdx.go p (List.range' a n) a=dyckSearchFrom p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (bif p a then a else List.findIdx.go p (List.range' (a+1) n) (a+1))=(bif p a then a else dyckSearchFrom p (a+1) n)
    rw [ih (a+1)]

abbrev dyckRetPred (p:DyckWord) (i:Nat) := decide (dyckUp p.toList (i+1)=dyckDown p.toList (i+1))

theorem dyckFirstEq (p:DyckWord) : p.firstReturn=dyckSearchFrom (dyckRetPred p) 0 p.toList.length := by
  change List.findIdx.go (dyckRetPred p) (List.range p.toList.length) 0=_
  rw [dyckRangeRange',dyckFindIdxGo]

theorem dyckFirstSpec (p:DyckWord) : DyckSearchSpec (dyckRetPred p) 0 p.toList.length p.firstReturn := Eq.mpr (congrArg (DyckSearchSpec (dyckRetPred p) 0 p.toList.length) (dyckFirstEq p)) (dyckSearchSpec _ _ _)

abbrev DyckRetBefore (c d e f r:Nat) := ∀ i u v,NLt i r→Cell c d (i+1) u→Cell e f (i+1) v→u≠v
abbrev DyckRetAt (c d e f L r:Nat) := ∀ u v,NLt r L→Cell c d (r+1) u→Cell e f (r+1) v→u=v
abbrev DyckReturnZeroLaw := ∀ (r:Nat),NLe r 0 → r = 0
abbrev DyckReturnPosLaw := ∀ a b c d e f L r,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→NLt 0 r
abbrev DyckReturnLtLaw := ∀ c d e f L r,DyckFinal c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→NLt r L
abbrev DyckReturnHitLaw := ∀ c d e f L r u v,DyckFinal c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→Cell c d (r+1) u→Cell e f (r+1) v→u=v
abbrev DyckReturnBeforeLaw := ∀ c d e f L r i u v,DyckPrefix c d e f L→NLe r L→DyckRetBefore c d e f r→NLt i r→Cell c d (i+1) u→Cell e f (i+1) v→NLt v u

theorem dyckSearchWitness (p:DyckWord) (c d e f:Nat) (ups:DyckUpCells c d p) (downs:DyckDownCells e f p) :
    NLe p.firstReturn p.toList.length ∧ DyckRetBefore c d e f p.firstReturn ∧ DyckRetAt c d e f p.toList.length p.firstReturn := by
  have h:=dyckFirstSpec p
  refine ⟨(nLeIff _ _).mpr (Eq.mp (congrArg (p.firstReturn≤·) (Nat.zero_add _)) h.high),?_,?_⟩
  · intro i u v hi hu hv eq
    have iLt:= (nLtIff _ _).mp hi
    have ile := (nLeIff _ _).mpr (Nat.le_trans iLt (Eq.mp (congrArg (p.firstReturn≤·) (Nat.zero_add _)) h.high))
    have eu := cellUnique hu (ups (i+1) ile)
    have ev := cellUnique hv (downs (i+1) ile)
    have e : dyckUp p.toList (i+1)=dyckDown p.toList (i+1) := eu.symm.trans (eq.trans ev)
    exact Bool.noConfusion ((h.miss i (Nat.zero_le _) iLt).symm.trans (show dyckRetPred p i=true from decide_eq_true e))
  · intro u v hr hu hv
    have rLe := (nLeIff _ _).mpr ((nLtIff _ _).mp hr)
    have eu := cellUnique hu (ups (p.firstReturn+1) rLe)
    have ev := cellUnique hv (downs (p.firstReturn+1) rLe)
    have rt := h.hit (Eq.mpr (congrArg (Nat.lt p.firstReturn) (Nat.zero_add _)) ((nLtIff _ _).mp hr))
    exact eu.trans ((of_decide_eq_true rt).trans ev.symm)

theorem dyckNonemptyLength (p:DyckWord) (h:p≠cleanDyckZero) : 0<p.toList.length := by
  cases hl:p.toList with
  | nil => exact False.elim (h (dyckListExt p cleanDyckZero hl))
  | cons a l => exact Nat.zero_lt_succ _

theorem dyckReturnZeroValue (law:DyckReturnZeroLaw) : cleanDyckZero.firstReturn=0 := by
  have hs:=dyckFirstSpec cleanDyckZero
  exact law _ ((nLeIff _ _).mpr hs.high)

theorem dyckReturnPosValue (app:AppendLaw) (law:DyckReturnPosLaw) (p:DyckWord) (h:p≠cleanDyckZero) : 0<p.firstReturn := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  exact bad ((nLtIff _ _).mp (law a b c d e f _ _ u0 d0 bound step0 step1 pfx sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))))

theorem dyckReturnLtValue (app:AppendLaw) (law:DyckReturnLtLaw) (p:DyckWord) (h:p≠cleanDyckZero) : p.firstReturn<p.toList.length := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  exact bad ((nLtIff _ _).mp (law c d e f _ _ final sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))))

theorem dyckReturnHitValue (app:AppendLaw) (ltLaw:DyckReturnLtLaw) (law:DyckReturnHitLaw) (p:DyckWord) (h:p≠cleanDyckZero) : dyckUp p.toList (p.firstReturn+1)=dyckDown p.toList (p.firstReturn+1) := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have hl := law c d e f p.toList.length p.firstReturn (dyckUp p.toList (p.firstReturn+1)) (dyckDown p.toList (p.firstReturn+1)) final sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))
  have leR := (nLtIff _ _).mpr (dyckReturnLtValue app ltLaw p h)
  exact bad (hl (ups _ leR) (downs _ leR))

theorem dyckReturnBeforeValue (app:AppendLaw) (law:DyckReturnBeforeLaw) (p:DyckWord) (i:Nat) (hi:i<p.firstReturn) : dyckDown p.toList (i+1)<dyckUp p.toList (i+1) := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have h := (nLeIff _ _).mpr (Nat.le_trans hi ((nLeIff _ _).mp sr.1))
  exact bad ((nLtIff _ _).mp (law c d e f _ _ i _ _ pfx sr.1 sr.2.1 ((nLtIff _ _).mpr hi) (ups _ h) (downs _ h)))
end Peanlib.ScopeListSum
