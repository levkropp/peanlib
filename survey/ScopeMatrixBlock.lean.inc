namespace Peanlib.MatrixSelect
universe u v w z
def depDecode {A:Type u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (k:Nat) (hk:k=pc P) : A :=
  if h:k=1 then f (pcRead P (hk.symm.trans h)) else g (fun hp=>h (hk.trans (pcYes P hp)))
theorem depIteCode {A:Type u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) :
    dite P f g=depDecode P f g (pc P) rfl := by
  unfold depDecode
  by_cases hp:P
  · rw [dif_pos hp,dif_pos (pcYes P hp)]
  · have hn:pc P≠1:=fun h=>hp (pcRead P h)
    rw [dif_neg hp,dif_neg hn]
theorem depIteSelectedPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) :
    dite P f g=depDecode P f g (sel (pc P) 1 1 0) (pcSelectedPA c P).symm :=
  Eq.rec (motive:=fun k _=>∀ hk:k=pc P,dite P f g=depDecode P f g k hk)
    (fun _=>depIteCode P f g) (pcSelectedPA c P) _
theorem depIteYesPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (h:P) :
    dite P f g=f h := by
  refine (depIteSelectedPA c P f g).trans ?_
  unfold depDecode
  have e:sel (pc P) 1 1 0=1:=congrArg (fun k=>sel k 1 1 0) (pcYes P h)
  rw [dif_pos e]
theorem depIteNoPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (f:P→A) (g:¬P→A) (h:¬P) :
    dite P f g=g h := by
  refine (depIteSelectedPA c P f g).trans ?_
  unfold depDecode
  have e:sel (pc P) 1 1 0=0:=congrArg (fun k=>sel k 1 1 0) (pcNo P h)
  have ne:sel (pc P) 1 1 0≠1:=fun h=>Nat.noConfusion (e.symm.trans h)
  rw [dif_neg ne]
def blockCF {M:Type u} {N:Type v} {O:Type w} {R:Type z} [DecidableEq O] [Zero R] (A:O→Matrix M N R) : Matrix (M×O) (N×O) R :=
  fun p q=>if p.2=q.2 then A p.2 p.1 q.1 else 0
def blockDepCF {O:Type u} {M:O→Type v} {N:O→Type w} {R:Type z} [DecidableEq O] [Zero R] (A:∀ i,Matrix (M i) (N i) R) : Matrix (Sigma M) (Sigma N) R :=
  fun p q=>if h:p.1=q.1 then A p.1 p.2 (cast (congrArg N h.symm) q.2) else 0
theorem blockEqPA (c:Cert) {M:Type u} {N:Type v} {O:Type w} {R:Type z} [DecidableEq O] [Zero R]
    (A:O→Matrix M N R) (i:M) (j:N) (k:O) : blockCF A (i,k) (j,k)=A k i j :=
  iteValueYesPA c (k=k) (A k i j) 0 rfl
theorem blockNePA (c:Cert) {M:Type u} {N:Type v} {O:Type w} {R:Type z} [DecidableEq O] [Zero R]
    (A:O→Matrix M N R) (i:M) (j:N) {k k':O} (h:k≠k') : blockCF A (i,k) (j,k')=0 :=
  iteValueNoPA c (k=k') (A k i j) 0 h
theorem blockDepEqPA (c:Cert) {O:Type u} {M:O→Type v} {N:O→Type w} {R:Type z} [DecidableEq O] [Zero R]
    (A:∀ i,Matrix (M i) (N i) R) (k:O) (i:M k) (j:N k) : blockDepCF A ⟨k,i⟩ ⟨k,j⟩=A k i j :=
  depIteYesPA c (k=k) (fun h=>A k i (cast (congrArg N h.symm) j)) (fun _=>0) rfl
theorem blockDepNePA (c:Cert) {O:Type u} {M:O→Type v} {N:O→Type w} {R:Type z} [DecidableEq O] [Zero R]
    (A:∀ i,Matrix (M i) (N i) R) {k k':O} (i:M k) (j:N k') (h:k≠k') : blockDepCF A ⟨k,i⟩ ⟨k',j⟩=0 :=
  depIteNoPA c (k=k') (fun h=>A k i (cast (congrArg N h.symm) j)) (fun _=>0) h
theorem blockCrossPA (c:Cert) {M:Type u} {N:Type v} {O:Type w} {R:Type z} [DecidableEq O] [Zero R]
    (A:O→Matrix M N R) {k k':O} (i:M) (j:N) :
    blockCF A (i,k) (j,k')=blockDepCF (M:=fun _=>M) (N:=fun _=>N) A ⟨k,i⟩ ⟨k',j⟩ := by
  by_cases h:k=k'
  · cases h
    exact (blockEqPA c A i j k).trans (blockDepEqPA c (M:=fun _=>M) (N:=fun _=>N) A k i j).symm
  · exact (blockNePA c A i j h).trans (blockDepNePA c (M:=fun _=>M) (N:=fun _=>N) A i j h).symm
end Peanlib.MatrixSelect
