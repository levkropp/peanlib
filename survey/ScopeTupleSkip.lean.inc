namespace Peanlib.TupleSkip
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleInsert Peanlib.FinTupleCons
universe u v
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
def pairTag (a b:Nat) := (a+b)*(a+b)+a
def sel (i j d z:Nat) := if i=j then d else z
abbrev Graph (i j d z x:Nat) := NP (i=j→x=d) (i≠j→x=z)
theorem selGraph (i j d z:Nat) : Graph i j d z (sel i j d z) :=
  fun reject=>reject (fun h=>if_pos h) (fun h=>if_neg h)
theorem uniquePA (cert:Cert) (i j d z x y:Nat) (hx:Graph i j d z x) (hy:Graph i j d z y) : x=y :=
  Decidable.byContradiction (fun no=>cert (fun law _=>no (law i j d z x y hx hy)))
def pc (P:Prop) [Decidable P] : Nat := if P then 1 else 0
theorem pcYes (P:Prop) [Decidable P] (h:P) : pc P=1 := if_pos h
theorem pcNo (P:Prop) [Decidable P] (h:¬P) : pc P=0 := if_neg h
theorem pcRead (P:Prop) [Decidable P] (h:pc P=1) : P := by
  by_cases hp:P
  · exact hp
  · exact False.elim (Nat.noConfusion ((pcNo P hp).symm.trans h))
theorem pcGraph (P:Prop) [Decidable P] : Graph (pc P) 1 1 0 (pc P) :=
  fun reject=>reject id (fun no=>pcNo P (fun h=>no (pcYes P h)))
theorem pcSelectedPA (c:Cert) (P:Prop) [Decidable P] :
    pc P=sel (pc P) 1 1 0 := uniquePA c _ _ _ _ _ _ (pcGraph P) (selGraph _ _ _ _)
def depDecode {A:Sort u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (k:Nat) (hk:k=pc P) : A :=
  if h:k=1 then f (pcRead P (hk.symm.trans h)) else g (fun hp=>h (hk.trans (pcYes P hp)))
theorem depIteCode {A:Sort u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) :
    dite P f g=depDecode P f g (pc P) rfl := by
  unfold depDecode
  by_cases hp:P
  · rw [dif_pos hp,dif_pos (pcYes P hp)]
  · have hn:pc P≠1:=fun h=>hp (pcRead P h)
    rw [dif_neg hp,dif_neg hn]
theorem depIteSelectedPA (c:Cert) {A:Sort u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) :
    dite P f g=depDecode P f g (sel (pc P) 1 1 0) (pcSelectedPA c P).symm :=
  Eq.rec (motive:=fun k _=>∀ hk:k=pc P,dite P f g=depDecode P f g k hk)
    (fun _=>depIteCode P f g) (pcSelectedPA c P) _
theorem depIteYesPA (c:Cert) {A:Sort u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (h:P) :
    dite P f g=f h := by
  refine (depIteSelectedPA c P f g).trans ?_
  unfold depDecode
  have e:sel (pc P) 1 1 0=1:=congrArg (fun k=>sel k 1 1 0) (pcYes P h)
  rw [dif_pos e]
theorem depIteNoPA (c:Cert) {A:Sort u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (h:¬P) :
    dite P f g=g h := by
  refine (depIteSelectedPA c P f g).trans ?_
  unfold depDecode
  have e:sel (pc P) 1 1 0=0:=congrArg (fun k=>sel k 1 1 0) (pcNo P h)
  have ne:sel (pc P) 1 1 0≠1:=fun h=>Nat.noConfusion (e.symm.trans h)
  rw [dif_neg ne]
theorem lowBoundPA (c:Cert) {n i:Nat} (h:i<n) : i<n+1 :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no)))
theorem highBoundPA (c:Cert) {n i:Nat} (h:i<n) : i+1<n+1 :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no))))
abbrev SkipGraph (p i x:Nat) := NP (NLt i p→x=i) (NLe p i→x=i+1)
theorem skipUniquePA (c:Cert) {p i x y:Nat} (h:SkipGraph p i x) (g:SkipGraph p i y) : x=y :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law p i x y h g))))))
theorem skipZeroPA (c:Cert) {i x:Nat} (g:SkipGraph 0 i x) : x=i+1 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law i x g)))))))
def succCF (c:Cert) {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,highBoundPA c i.isLt⟩
def castSuccCF (c:Cert) {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val,lowBoundPA c i.isLt⟩
def skipCF (c:Cert) {n:Nat} (p:Fin (n+1)) (i:Fin n) : Fin (n+1) :=
  if i.castSucc<p then castSuccCF c i else succCF c i
theorem skipCodeGraph (c:Cert) {n:Nat} (p:Fin (n+1)) (i:Fin n) : SkipGraph p.val i.val (skipCF c p i).val := by
  intro reject
  apply reject
  · intro h
    exact congrArg Fin.val (if_pos (show i.castSucc<p from (nLtIff _ _).mp h))
  · intro h
    exact congrArg Fin.val (if_neg (show ¬i.castSucc<p from Nat.not_lt_of_ge ((nLeIff _ _).mp h)))
theorem nativeSkipGraph {n:Nat} (p:Fin (n+1)) (i:Fin n) : SkipGraph p.val i.val (p.succAbove i).val := by
  intro reject
  apply reject
  · intro h
    exact congrArg Fin.val (if_pos (show i.castSucc<p from (nLtIff _ _).mp h))
  · intro h
    exact congrArg Fin.val (if_neg (show ¬i.castSucc<p from Nat.not_lt_of_ge ((nLeIff _ _).mp h)))
theorem skipReadPA (c:Cert) {n:Nat} (p:Fin (n+1)) (i:Fin n) : skipCF c p i=p.succAbove i :=
  Fin.eq_of_val_eq (skipUniquePA c (skipCodeGraph c p i) (nativeSkipGraph p i))
def removeCF (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (p:Fin (n+1)) (f:∀ i,A i) :
    ∀ i:Fin n,A (skipCF c p i) := fun i=>f (skipCF c p i)
theorem removeApplyPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (p:Fin (n+1)) (f:∀ i,A i) (i:Fin n) :
    removeCF c p f i=f (p.succAbove i) := by
  have h:=skipReadPA c p i
  exact (Peanlib.FinTupleIndex.transportDep (β:=A) h f)
def tailCF (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (f:∀ i,A i) : ∀ i:Fin n,A (succCF c i) :=
  fun i=>f (succCF c i)
theorem removeZeroPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (f:∀ i,A i) :
    removeCF c (zeroAt n) f=tailCF c f :=
  Eq.refl (removeCF c (zeroAt n) f)
theorem removeConstPA (c:Cert) {A:Type u} {n:Nat} (i:Fin (n+1)) (a:A) :
    removeCF c (A:=fun _=>A) i (fun _=>a)=(fun _=>a) :=
  Eq.refl (removeCF c (A:=fun _=>A) i (fun _=>a))
theorem insertSamePA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:A i) (p:∀ j,A (i.succAbove j)) :
    Peanlib.FinTupleInsert.insertCF i x p i=x := by
  unfold Peanlib.FinTupleInsert.insertCF
  exact depIteYesPA c (i=i) _ _ rfl
theorem insertLeftInjPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} {p:Fin (n+1)} (f:∀ i,A (p.succAbove i)) :
    Function.Injective (fun x:A p=>Peanlib.FinTupleInsert.insertCF p x f) := by
  intro a b h
  exact (insertSamePA c p a f).symm.trans ((congrArg (fun g=>g p) h).trans (insertSamePA c p b f))
theorem tailDefPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} {q:∀ i,A i} :
    tailCF c (fun k=>q k)=(fun k:Fin n=>q k.succ) := Eq.refl (tailCF c q)
theorem tailConsPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ) :
    tailCF c (consCF x p)=p := Eq.refl (tailCF c (consCF x p))
theorem consCompPA (c:Cert) {n:Nat} {A:Sort u} (x:A) (p:Fin n→A) :
    consCF (α:=fun _=>A) x p ∘ succCF c=p := tailConsPA c (A:=fun _=>A) x p
theorem consCasesComputePA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u}
    {M:(∀ i,A i)→Sort v} (step:∀ (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),M (consCF x p))
    (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ) :
    step (consCF x p (zeroAt n)) (tailCF c (consCF x p))=step x p :=
  Eq.refl (step (consCF x p (zeroAt n)) (tailCF c (consCF x p)))
end Peanlib.TupleSkip
