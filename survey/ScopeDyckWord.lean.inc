namespace Peanlib.ScopeListSum
open DyckStep

def dyckFlag (s a:DyckStep) : Nat := DyckStep.casesOn s (DyckStep.casesOn a 1 0) (DyckStep.casesOn a 0 1)

def dyckCount (s:DyckStep) : List DyckStep→Nat
 | []=>0
 | a::l=>dyckCount s l+dyckFlag s a

theorem dyckCountGo (s:DyckStep) (l:List DyckStep) (acc:Nat) : List.countP.go (fun a=>a==s) l acc=dyckCount s l+acc := by
  induction l generalizing acc with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    cases a <;> cases s
    · exact (ih (acc+1)).trans ((congrArg (dyckCount U l+·) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm)
    · exact ih acc
    · exact ih acc
    · exact (ih (acc+1)).trans ((congrArg (dyckCount D l+·) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm)

theorem dyckCountEq (s:DyckStep) (l:List DyckStep) : l.count s=dyckCount s l := (dyckCountGo s l 0).trans (Nat.add_zero _)

theorem dyckCountCons (s a : DyckStep) (l:List DyckStep) : (a::l).count s=l.count s+dyckFlag s a := by
  rw [dyckCountEq,dyckCountEq]
  rfl

def dyckRead : List DyckStep→Nat→DyckStep
 | [],_=>D
 | a::_,0=>a
 | _::l,i+1=>dyckRead l i

theorem dyckCountPrefixStep (s:DyckStep) (l:List DyckStep) (i:Nat) (hi:i<l.length) :
    (l.take (i+1)).count s=(l.take i).count s+dyckFlag s (dyckRead l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => exact dyckCountCons s a []
    | succ i =>
      change (a::l.take (i+1)).count s=(a::l.take i).count s+dyckFlag s (dyckRead l i)
      rw [dyckCountCons,dyckCountCons,ih i (Nat.lt_of_succ_lt_succ hi)]
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm (dyckFlag s a) (dyckFlag s (dyckRead l i))]

theorem dyckTakeFull (l:List DyckStep) : l.take l.length=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

abbrev dyckBit (l:List DyckStep) (i:Nat) := dyckFlag U (dyckRead l i)
abbrev dyckUp (l:List DyckStep) (i:Nat) := (l.take i).count U
abbrev dyckDown (l:List DyckStep) (i:Nat) := (l.take i).count D

theorem dyckBitBound (l:List DyckStep) (i:Nat) : dyckBit l i≤1 := by
  unfold dyckBit
  cases dyckRead l i with
  | U => exact Nat.le_refl _
  | D => exact Nat.zero_le _

theorem dyckBitIsU (a:DyckStep) (h:dyckFlag U a=1) : a=U := by cases a with | U=>rfl | D=>cases h

theorem dyckBitIsD (a:DyckStep) (h:dyckFlag U a=0) : a=D := by cases a with | U=>cases h | D=>rfl

theorem dyckReadHead (l:List DyckStep) (h:l≠[]) : dyckRead l 0=l.head h := by cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem dyckReadLast (l:List DyckStep) (h:l≠[]) : dyckRead l (l.length-1)=l.getLast h := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih (fun h=>nomatch h)

abbrev DyckInitU (c d:Nat) := Cell c d 0 0
abbrev DyckInitD (e f:Nat) := Cell e f 0 0
abbrev DyckBitBound (a b L:Nat) := ∀ i x,NLt i L→Cell a b i x→NLe x 1
abbrev DyckStep0 (a b c d e f L:Nat) := ∀ i u v,NLt i L→Cell a b i 0→Cell c d i u→Cell e f i v→NPair (Cell c d (i+1) u) (Cell e f (i+1) (v+1))
abbrev DyckStep1 (a b c d e f L:Nat) := ∀ i u v,NLt i L→Cell a b i 1→Cell c d i u→Cell e f i v→NPair (Cell c d (i+1) (u+1)) (Cell e f (i+1) v)
abbrev DyckPrefix (c d e f L:Nat) := ∀ i u v,NLe i L→Cell c d i u→Cell e f i v→NLe v u
abbrev DyckFinal (c d e f L:Nat) := ∀ u v,Cell c d L u→Cell e f L v→u=v
abbrev DyckBitLaw := ∀ x,NLe x 1→(x=0→False)→x=1
abbrev DyckLengthLaw := ∀ a b c d e f L u v,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckFinal c d e f L→Cell c d L u→Cell e f L v→2*u=L
abbrev DyckEqualLaw := ∀ c d e f L u v,DyckFinal c d e f L→Cell c d L u→Cell e f L v→u=v
abbrev DyckHeadLaw := ∀ a b c d e f L x,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→NLt 0 L→Cell a b 0 x→x=1
abbrev DyckLastLaw := ∀ a b c d e f L i x,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→DyckFinal c d e f L→i+1=L→Cell a b i x→x=0
abbrev DyckBitCells (a b:Nat) (p:DyckWord) := ∀ i,NLt i p.toList.length→Cell a b i (dyckBit p.toList i)
abbrev DyckUpCells (c d:Nat) (p:DyckWord) := ∀ i,NLe i p.toList.length→Cell c d i (dyckUp p.toList i)
abbrev DyckDownCells (e f:Nat) (p:DyckWord) := ∀ i,NLe i p.toList.length→Cell e f i (dyckDown p.toList i)

theorem dyckWordWitness (app:AppendLaw) (p:DyckWord) (no:∀ a b c d e f,
    DyckInitU c d→DyckInitD e f→DyckBitBound a b p.toList.length→DyckStep0 a b c d e f p.toList.length→DyckStep1 a b c d e f p.toList.length→DyckPrefix c d e f p.toList.length→DyckFinal c d e f p.toList.length→DyckBitCells a b p→DyckUpCells c d p→DyckDownCells e f p→False) : False := by
  let L:=p.toList.length
  apply tableExists app (dyckBit p.toList) L
  intro a na; apply na; intro b bits
  apply tableExists app (dyckUp p.toList) (L+1)
  intro c nc; apply nc; intro d ups
  apply tableExists app (dyckDown p.toList) (L+1)
  intro e ne; apply ne; intro f downs
  have uc : DyckUpCells c d p := fun i hi=>ups i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi)))
  have dc : DyckDownCells e f p := fun i hi=>downs i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi)))
  have u0 : DyckInitU c d := uc 0 ((nLeIff _ _).mpr (Nat.zero_le _))
  have d0 : DyckInitD e f := dc 0 ((nLeIff _ _).mpr (Nat.zero_le _))
  have bound : DyckBitBound a b L := by
    intro i x hi hx
    exact Eq.mpr (congrArg (fun t=>NLe t 1) (cellUnique hx (bits i hi))) ((nLeIff _ _).mpr (dyckBitBound p.toList i))
  have step0 : DyckStep0 a b c d e f L := by
    intro i u v hi hb hu hv no'
    have h := (nLtIff _ _).mp hi
    have b := (cellUnique hb (bits i hi)).symm
    have bd := dyckBitIsD _ b
    have eu := cellUnique hu (uc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have ed := cellUnique hv (dc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have up := dyckCountPrefixStep U p.toList i h
    have down := dyckCountPrefixStep D p.toList i h
    change dyckUp p.toList (i+1)=dyckUp p.toList i+dyckFlag U (dyckRead p.toList i) at up
    change dyckDown p.toList (i+1)=dyckDown p.toList i+dyckFlag D (dyckRead p.toList i) at down
    rw [bd,← eu] at up
    rw [bd,← ed] at down
    exact no' (Eq.mp (congrArg (Cell c d (i+1)) up) (uc (i+1) hi)) (Eq.mp (congrArg (Cell e f (i+1)) down) (dc (i+1) hi))
  have step1 : DyckStep1 a b c d e f L := by
    intro i u v hi hb hu hv no'
    have h := (nLtIff _ _).mp hi
    have b := (cellUnique hb (bits i hi)).symm
    have bu := dyckBitIsU _ b
    have eu := cellUnique hu (uc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have ed := cellUnique hv (dc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have up := dyckCountPrefixStep U p.toList i h
    have down := dyckCountPrefixStep D p.toList i h
    change dyckUp p.toList (i+1)=dyckUp p.toList i+dyckFlag U (dyckRead p.toList i) at up
    change dyckDown p.toList (i+1)=dyckDown p.toList i+dyckFlag D (dyckRead p.toList i) at down
    rw [bu,← eu] at up
    rw [bu,← ed] at down
    exact no' (Eq.mp (congrArg (Cell c d (i+1)) up) (uc (i+1) hi)) (Eq.mp (congrArg (Cell e f (i+1)) down) (dc (i+1) hi))
  have pfx : DyckPrefix c d e f L := by
    intro i u v hi hu hv
    rw [cellUnique hu (uc i hi),cellUnique hv (dc i hi)]
    exact (nLeIff _ _).mpr (p.count_D_le_count_U i)
  have final : DyckFinal c d e f L := by
    intro u v hu hv
    have hl := (nLeIff _ _).mpr (Nat.le_refl L)
    have ex := cellUnique hu (uc L hl)
    have ey := cellUnique hv (dc L hl)
    unfold dyckUp at ex; unfold dyckDown at ey
    rw [dyckTakeFull] at ex ey
    exact ex.trans (p.count_U_eq_count_D.trans ey.symm)
  exact no a b c d e f u0 d0 bound step0 step1 pfx final bits uc dc

theorem dyckStepDichotomy (law:DyckBitLaw) (s:DyckStep) : s=U∨s=D := by
  let : Decidable (s=D) := match s with | U=>isFalse (fun h=>DyckStep.noConfusion h) | D=>isTrue rfl
  by_cases h:s=D
  · exact Or.inr h
  · have hb : dyckFlag U s≤1 := by cases s with | U=>exact Nat.le_refl _ | D=>exact Nat.zero_le _
    exact Or.inl (dyckBitIsU _ (law _ ((nLeIff _ _).mpr hb) (fun e=>h (dyckBitIsD _ e))))

theorem dyckLengthValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : 2*p.semilength=p.toList.length := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  let L:=p.toList.length
  have leL := (nLeIff L L).mpr (Nat.le_refl _)
  have up:=ups L leL
  have down:=downs L leL
  unfold dyckUp at up; unfold dyckDown at down
  rw [dyckTakeFull] at up down
  exact bad (law a b c d e f L _ _ u0 d0 bound step0 step1 final up down)

theorem dyckEqualValue (app:AppendLaw) (law:DyckEqualLaw) (p:DyckWord) : p.semilength=p.toList.count D := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  let L:=p.toList.length
  have leL := (nLeIff L L).mpr (Nat.le_refl _)
  have up:=ups L leL
  have down:=downs L leL
  unfold dyckUp at up; unfold dyckDown at down
  rw [dyckTakeFull] at up down
  exact bad (law c d e f L _ _ final up down)

theorem dyckHeadValue (app:AppendLaw) (law:DyckHeadLaw) (p:DyckWord) (h:p.toList≠[]) : p.toList.head h=U := by
  have pos : 0<p.toList.length := by cases hl:p.toList with | nil=>exact False.elim (h hl) | cons a l=>exact Nat.zero_lt_succ _
  have e : dyckBit p.toList 0=1 := by
    apply Decidable.byContradiction; intro bad
    apply dyckWordWitness app p
    intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
    have hp := (nLtIff _ _).mpr pos
    exact bad (law a b c d e f p.toList.length _ u0 d0 bound step0 step1 pfx hp (bits 0 hp))
  exact (dyckReadHead p.toList h).symm.trans (dyckBitIsU _ e)

theorem dyckLastValue (app:AppendLaw) (law:DyckLastLaw) (p:DyckWord) (h:p.toList≠[]) : p.toList.getLast h=D := by
  have pos : 0<p.toList.length := by cases hl:p.toList with | nil=>exact False.elim (h hl) | cons a l=>exact Nat.zero_lt_succ _
  have he : p.toList.length-1+1=p.toList.length := (Nat.add_comm _ _).trans (addSub pos)
  have e : dyckBit p.toList (p.toList.length-1)=0 := by
    apply Decidable.byContradiction; intro bad
    apply dyckWordWitness app p
    intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
    have hp := (nLtIff _ _).mpr (Eq.mp (congrArg (Nat.lt (p.toList.length-1)) he) (Nat.lt_succ_self _))
    exact bad (law a b c d e f p.toList.length _ _ u0 d0 bound step0 step1 pfx final he (bits _ hp))
  exact (dyckReadLast p.toList h).symm.trans (dyckBitIsD _ e)
def cleanDyckZero : DyckWord := ⟨[],rfl,fun i=>by cases i <;> exact Nat.le_refl 0⟩

theorem dyckLengthZero (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) (h:p.toList.length=0) : p.semilength=0 := by
  have e := (dyckLengthValue app law p).trans h
  cases hs:p.semilength with
  | zero => rfl
  | succ n =>
    have pos := Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ n)
    rw [hs] at e
    exact False.elim (Nat.ne_of_gt pos e)

theorem dyckSemiZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckZero.semilength=0 := dyckLengthZero app law cleanDyckZero rfl

theorem dyckNilValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : p.toList=[] ↔ p=cleanDyckZero := by
  constructor
  · intro h
    have e := dyckLengthZero app law p (congrArg List.length h)
    have len := (dyckLengthValue app law p).symm.trans ((congrArg (2*·) e).trans (Nat.mul_zero _))
    cases p with
    | mk l hu hd =>
      cases l with
      | nil => rfl
      | cons a l => exact False.elim (Nat.noConfusion len)
  · intro e; cases e; rfl

theorem dyckNeNilValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : p.toList≠[] ↔ p≠cleanDyckZero := ⟨fun h e=>h ((dyckNilValue app law p).mpr e),fun h e=>h ((dyckNilValue app law p).mp e)⟩
theorem dyckListExt (p q:DyckWord) (h:p.toList=q.toList) : p=q := by
  cases p with
  | mk l hu hd =>
    cases q with
    | mk r vu vd => cases h; rfl

def dyckStepDecEq (a b:DyckStep) : Decidable (a=b) := by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (fun e=>DyckStep.noConfusion e)
  · exact isFalse (fun e=>DyckStep.noConfusion e)
  · exact isTrue rfl

def dyckListEqDec : (l r : List DyckStep)→Decidable (l=r)
 | [], []=>isTrue rfl
 | [], _::_=>isFalse (fun e=>nomatch e)
 | _::_, []=>isFalse (fun e=>nomatch e)
 | a::l,b::r=>match dyckStepDecEq a b,dyckListEqDec l r with
   | isTrue h,isTrue t=>isTrue (by cases h; cases t; rfl)
   | isFalse h,_=>isFalse (fun e=>h (List.cons.inj e).1)
   | _,isFalse h=>isFalse (fun e=>h (List.cons.inj e).2)

def dyckEqDec (p q:DyckWord) : Decidable (p=q) := match dyckListEqDec p.toList q.toList with
 | isTrue h=>isTrue (dyckListExt p q h)
 | isFalse h=>isFalse (fun e=>h (congrArg DyckWord.toList e))
end Peanlib.ScopeListSum
