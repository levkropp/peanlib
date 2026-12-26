namespace Peanlib.MatrixSelect
universe u v w x y
def sumTag {L:Type u} {R:Type v} : L⊕R→Nat := Sum.elim (fun _=>0) (fun _=>1)
def readLeft {L:Type u} {R:Type v} (s:L⊕R) (h:sumTag s=0) : L :=
  Sum.rec (motive:=fun s=>sumTag s=0→L) (fun a _=>a) (fun _ e=>False.elim (Nat.noConfusion e)) s h
def readRight {L:Type u} {R:Type v} (s:L⊕R) (h:sumTag s=1) : R :=
  Sum.rec (motive:=fun s=>sumTag s=1→R) (fun _ e=>False.elim (Nat.noConfusion e)) (fun b _=>b) s h
theorem tagOne {L:Type u} {R:Type v} (s:L⊕R) (h:sumTag s≠0) : sumTag s=1 := by
  cases s with
  | inl a=>exact False.elim (h rfl)
  | inr b=>rfl
theorem tagGraph {L:Type u} {R:Type v} (s:L⊕R) : Graph (sumTag s) 0 0 1 (sumTag s) :=
  fun reject=>reject id (tagOne s)
theorem tagSelectedPA (c:Cert) {L:Type u} {R:Type v} (s:L⊕R) : sumTag s=sel (sumTag s) 0 0 1 :=
  uniquePA c _ _ _ _ _ _ (tagGraph s) (selGraph _ _ _ _)
def sumDecode {L:Type u} {R:Type v} {A:Type w} (f:L→A) (g:R→A) (s:L⊕R) (k:Nat) (hk:sumTag s=k) : A :=
  if h:k=0 then f (readLeft s (hk.trans h)) else g (readRight s (tagOne s (fun e=>h (hk.symm.trans e))))
theorem sumDecodeNative {L:Type u} {R:Type v} {A:Type w} (f:L→A) (g:R→A) (s:L⊕R) :
    Sum.elim f g s=sumDecode f g s (sumTag s) rfl := by
  cases s <;> rfl
theorem sumReadPA (c:Cert) {L:Type u} {R:Type v} {A:Type w} (f:L→A) (g:R→A) (s:L⊕R) :
    Sum.elim f g s=sumDecode f g s (sel (sumTag s) 0 0 1) (tagSelectedPA c s) :=
  Eq.rec (motive:=fun k _=>∀ h:sumTag s=k,Sum.elim f g s=sumDecode f g s k h)
    (fun _=>sumDecodeNative f g s) (tagSelectedPA c s) _
def rowsCF {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix M K A) (R:Matrix N K A) : Matrix (M⊕N) K A :=
  Sum.elim L R
def colsCF {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix K M A) (R:Matrix K N A) : Matrix K (M⊕N) A :=
  fun i=>Sum.elim (L i) (R i)
def fromBlocksCF {M:Type u} {N:Type v} {P:Type w} {Q:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) : Matrix (M⊕N) (P⊕Q) R :=
  Sum.elim (fun i=>Sum.elim (A i) (B i)) (fun j=>Sum.elim (C j) (D j))
theorem rowLeftPA (c:Cert) {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix M K A) (R:Matrix N K A) (i:M) (j:K) :
    rowsCF L R (.inl i) j=L i j :=
  congrArg (fun f=>f j) (sumReadPA c L R (.inl i))
theorem rowRightPA (c:Cert) {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix M K A) (R:Matrix N K A) (i:N) (j:K) :
    rowsCF L R (.inr i) j=R i j :=
  congrArg (fun f=>f j) (sumReadPA c L R (.inr i))
theorem colLeftPA (c:Cert) {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix K M A) (R:Matrix K N A) (i:K) (j:M) :
    colsCF L R i (.inl j)=L i j :=
  sumReadPA c (L i) (R i) (.inl j)
theorem colRightPA (c:Cert) {M:Type u} {N:Type v} {K:Type w} {A:Type x} (L:Matrix K M A) (R:Matrix K N A) (i:K) (j:N) :
    colsCF L R i (.inr j)=R i j :=
  sumReadPA c (L i) (R i) (.inr j)
theorem tagLast {M:Type u} {N:Type v} {P:Type w} {Q:Type x} (r:M⊕N) (s:P⊕Q) (k:Nat) (h:pairTag (sumTag r) (sumTag s)=k)
    (h0:k≠0) (h1:k≠1) (h2:k≠2) : k=5 := by
  cases r with
  | inl i=>cases s with
    | inl j=>exact False.elim (h0 h.symm)
    | inr j=>exact False.elim (h1 h.symm)
  | inr i=>cases s with
    | inl j=>exact False.elim (h2 h.symm)
    | inr j=>exact h.symm
def blockDecode (c:Cert) {M:Type u} {N:Type v} {P:Type w} {Q:Type x} {R:Type y}
    (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (r:M⊕N) (s:P⊕Q)
    (k:Nat) (hk:pairTag (sumTag r) (sumTag s)=k) : R :=
  if h0:k=0 then
    A (readLeft r (addrLeftPA c _ 0 _ 0 (hk.trans h0))) (readLeft s (addrRightPA c _ 0 _ 0 (hk.trans h0)))
  else if h1:k=1 then
    B (readLeft r (addrLeftPA c _ 0 _ 1 (hk.trans h1))) (readRight s (addrRightPA c _ 0 _ 1 (hk.trans h1)))
  else if h2:k=2 then
    C (readRight r (addrLeftPA c _ 1 _ 0 (hk.trans h2))) (readLeft s (addrRightPA c _ 1 _ 0 (hk.trans h2)))
  else
    D (readRight r (addrLeftPA c _ 1 _ 1 (hk.trans (tagLast r s k hk h0 h1 h2))))
      (readRight s (addrRightPA c _ 1 _ 1 (hk.trans (tagLast r s k hk h0 h1 h2))))
theorem blockDecodeNative (c:Cert) {M:Type u} {N:Type v} {P:Type w} {Q:Type x} {R:Type y}
    (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (r:M⊕N) (s:P⊕Q) :
    fromBlocksCF A B C D r s=blockDecode c A B C D r s (pairTag (sumTag r) (sumTag s)) rfl := by
  cases r <;> cases s <;> rfl
theorem blockAddressPA (c:Cert) {M:Type u} {N:Type v} {P:Type w} {Q:Type x} (r:M⊕N) (s:P⊕Q) :
    pairTag (sumTag r) (sumTag s)=pairTag (sel (sumTag r) 0 0 1) (sel (sumTag s) 0 0 1) :=
  (congrArg (fun k=>pairTag k (sumTag s)) (tagSelectedPA c r)).trans (congrArg (pairTag (sel (sumTag r) 0 0 1)) (tagSelectedPA c s))
theorem blockReadPA (c:Cert) {M:Type u} {N:Type v} {P:Type w} {Q:Type x} {R:Type y}
    (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (r:M⊕N) (s:P⊕Q) :
    fromBlocksCF A B C D r s=blockDecode c A B C D r s (pairTag (sel (sumTag r) 0 0 1) (sel (sumTag s) 0 0 1)) (blockAddressPA c r s) :=
  Eq.rec (motive:=fun k _=>∀ h:pairTag (sumTag r) (sumTag s)=k,fromBlocksCF A B C D r s=blockDecode c A B C D r s k h)
    (fun _=>blockDecodeNative c A B C D r s) (blockAddressPA c r s) _
end Peanlib.MatrixSelect
