namespace Peanlib.MatrixSelect
universe u v w
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
def pairTag (a b:Nat) := (a+b)*(a+b)+a
def sel (i j d z:Nat) := if i=j then d else z
abbrev Graph (i j d z x:Nat) := NP (i=j→x=d) (i≠j→x=z)
theorem selGraph (i j d z:Nat) : Graph i j d z (sel i j d z) :=
  fun reject=>reject (fun h=>if_pos h) (fun h=>if_neg h)
theorem uniquePA (cert:Cert) (i j d z x y:Nat) (hx:Graph i j d z x) (hy:Graph i j d z y) : x=y :=
  Decidable.byContradiction (fun no=>cert (fun law _=>no (law i j d z x y hx hy)))
theorem joinPA (cert:Cert) (t u i j d z x y:Nat) (hx:Graph i j d z x) (hy:Graph t u x z y) :
    Graph (pairTag t i) (pairTag u j) d z y :=
  fun reject=>cert (fun _ rest=>rest (fun law _=>law t u i j d z x y hx hy reject))
theorem addrLeftPA (cert:Cert) (t u i j:Nat) (h:pairTag t i=pairTag u j) : t=u :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun forward _=>forward h (fun ht _=>no ht)))))
theorem addrRightPA (cert:Cert) (t u i j:Nat) (h:pairTag t i=pairTag u j) : i=j :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun forward _=>forward h (fun _ hi=>no hi)))))
theorem addrBuildPA (cert:Cert) (t u i j:Nat) (h:t=u) (g:i=j) : pairTag t i=pairTag u j :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun _ back=>no (back (fun reject=>reject h g))))))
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
theorem andCodePA (c:Cert) (P Q:Prop) [Decidable P] [Decidable Q] :
    pc (P∧Q)=sel (pc P) 1 (sel (pc Q) 1 1 0) 0 := by
  have g:Graph (pairTag (pc P) (pc Q)) (pairTag 1 1) 1 0 (pc (P∧Q)) := by
    intro reject
    exact reject
      (fun h=>pcYes (P∧Q) ⟨pcRead P (addrLeftPA c _ _ _ _ h),pcRead Q (addrRightPA c _ _ _ _ h)⟩)
      (fun no=>pcNo (P∧Q) (fun h=>no (addrBuildPA c _ _ _ _ (pcYes P h.1) (pcYes Q h.2))))
  exact uniquePA c _ _ _ _ _ _ g (joinPA c _ _ _ _ _ _ _ _
    (selGraph (pc Q) 1 1 0) (selGraph (pc P) 1 (sel (pc Q) 1 1 0) 0))
def decode {A:Type u} (k:Nat) (x y:A) := if k=1 then x else y
theorem iteCode {A:Type u} (P:Prop) [Decidable P] (x y:A) :
    (if P then x else y)=decode (pc P) x y := by
  by_cases h:P
  · rw [if_pos h,pcYes P h];rfl
  · rw [if_neg h,pcNo P h];rfl
theorem iteValueYesPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (x y:A) (h:P) :
    (if P then x else y)=x :=
  (iteCode P x y).trans ((congrArg (fun k=>decode k x y) (pcSelectedPA c P)).trans
    (congrArg (fun k=>decode (sel k 1 1 0) x y) (pcYes P h)))
theorem iteValueNoPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (x y:A) (h:¬P) :
    (if P then x else y)=y :=
  (iteCode P x y).trans ((congrArg (fun k=>decode k x y) (pcSelectedPA c P)).trans
    (congrArg (fun k=>decode (sel k 1 1 0) x y) (pcNo P h)))
theorem iteApplyPA (c:Cert) {A:Type u} {B:Type v} (f:A→B) (P:Prop) [Decidable P] (x y:A) :
    f (if P then x else y)=if P then f x else f y := by
  by_cases h:P
  · exact (congrArg f (iteValueYesPA c P x y h)).trans (iteValueYesPA c P (f x) (f y) h).symm
  · exact (congrArg f (iteValueNoPA c P x y h)).trans (iteValueNoPA c P (f x) (f y) h).symm
theorem andYesPA (c:Cert) {A:Type u} (P Q:Prop) [Decidable P] [Decidable Q] (x y:A) (hp:P) (hq:Q) :
    (if P∧Q then x else y)=x :=
  (iteCode (P∧Q) x y).trans ((congrArg (fun k=>decode k x y) (andCodePA c P Q)).trans
    ((congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcYes P hp)).trans
    (congrArg (fun k=>decode (sel 1 1 (sel k 1 1 0) 0) x y) (pcYes Q hq))))
theorem andNoPA (c:Cert) {A:Type u} (P Q:Prop) [Decidable P] [Decidable Q] (x y:A) (hn:¬(P∧Q)) :
    (if P∧Q then x else y)=y := by
  refine (iteCode (P∧Q) x y).trans ((congrArg (fun k=>decode k x y) (andCodePA c P Q)).trans ?_)
  by_cases hp:P
  · have hq:¬Q:=fun h=>hn ⟨hp,h⟩
    exact (congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcYes P hp)).trans
      (congrArg (fun k=>decode (sel 1 1 (sel k 1 1 0) 0) x y) (pcNo Q hq))
  · exact congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcNo P hp)
def singleCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] [DecidableEq N] [Zero R] (i:M) (j:N) (a:R) : Matrix M N R :=
  fun i' j'=>if i=i' ∧ j=j' then a else 0
def diagonalCF {N:Type u} {R:Type v} [DecidableEq N] [Zero R] (d:N→R) : Matrix N N R :=
  fun i j=>if i=j then d i else 0
def updateRowCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) : Matrix M N R :=
  fun i'=>if i'=i then b else A i'
def updateColCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) : Matrix M N R :=
  fun i j'=>if j'=j then b i else A i j'
end Peanlib.MatrixSelect
