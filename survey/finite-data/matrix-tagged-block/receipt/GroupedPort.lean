import Lean.Util.CollectAxioms
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Replay
set_option linter.unusedVariables false
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)


end Peanlib.ScopeListSum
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

universe u v w x y
open Peanlib.MatrixSelect

namespace Peanlib.ScopeListSum
theorem scopeExact_matrix_select_560ed9022cfc090f : ∀ {P:Type u} {Q:Type v} {M:Type w} {N:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (i:M) (j:P),fromBlocksCF A B C D (.inl i) (.inl j)=A i j := by
  intro P Q M N R A B C D i j
  exact blockReadPA Replay.exportedNegative A B C D (.inl i) (.inl j)

theorem scopeExact_matrix_select_60f6e8aaa9ae6e0d : ∀ {P:Type u} {Q:Type v} {M:Type w} {N:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (i:M) (j:Q),fromBlocksCF A B C D (.inl i) (.inr j)=B i j := by
  intro P Q M N R A B C D i j
  exact blockReadPA Replay.exportedNegative A B C D (.inl i) (.inr j)

theorem scopeExact_matrix_select_4e5e992d0831452f : ∀ {P:Type u} {Q:Type v} {M:Type w} {N:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (i:N) (j:P),fromBlocksCF A B C D (.inr i) (.inl j)=C i j := by
  intro P Q M N R A B C D i j
  exact blockReadPA Replay.exportedNegative A B C D (.inr i) (.inl j)

theorem scopeExact_matrix_select_f3190f229fdc5a0a : ∀ {P:Type u} {Q:Type v} {M:Type w} {N:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R) (i:N) (j:Q),fromBlocksCF A B C D (.inr i) (.inr j)=D i j := by
  intro P Q M N R A B C D i j
  exact blockReadPA Replay.exportedNegative A B C D (.inr i) (.inr j)

theorem scopeExact_matrix_select_aa3b78e36be447ee : ∀ {R:Type u} {M:Type v} {N:Type w} {K:Type x} (A:Matrix M K R) (B:Matrix N K R) (i:M) (j:K),rowsCF A B (.inl i) j=A i j := by
  intro R M N K A B i j
  exact rowLeftPA Replay.exportedNegative A B i j

theorem scopeExact_matrix_select_c818f1c47ddd6851 : ∀ {R:Type u} {M:Type v} {N:Type w} {K:Type x} (A:Matrix M K R) (B:Matrix N K R) (i:N) (j:K),rowsCF A B (.inr i) j=B i j := by
  intro R M N K A B i j
  exact rowRightPA Replay.exportedNegative A B i j

theorem scopeExact_matrix_select_6bdcac4b9cef920c : ∀ {R:Type u} {K:Type v} {M:Type w} {N:Type x} (A:Matrix K M R) (B:Matrix K N R) (i:K) (j:M),colsCF A B i (.inl j)=A i j := by
  intro R K M N A B i j
  exact colLeftPA Replay.exportedNegative A B i j

theorem scopeExact_matrix_select_8e630966d9a258ca : ∀ {R:Type u} {K:Type v} {M:Type w} {N:Type x} (A:Matrix K M R) (B:Matrix K N R) (i:K) (j:N),colsCF A B i (.inr j)=B i j := by
  intro R K M N A B i j
  exact colRightPA Replay.exportedNegative A B i j

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_560ed9022cfc090f
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_60f6e8aaa9ae6e0d
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_4e5e992d0831452f
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_f3190f229fdc5a0a
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_aa3b78e36be447ee
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_c818f1c47ddd6851
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_6bdcac4b9cef920c
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_8e630966d9a258ca

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromBlocks_apply₁₁
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_560ed9022cfc090f
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_560ed9022cfc090f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromBlocks_apply₁₂
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_60f6e8aaa9ae6e0d
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_60f6e8aaa9ae6e0d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromBlocks_apply₂₁
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_4e5e992d0831452f
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_4e5e992d0831452f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromBlocks_apply₂₂
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_f3190f229fdc5a0a
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_f3190f229fdc5a0a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromRows_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_aa3b78e36be447ee
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_aa3b78e36be447ee

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromRows_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_c818f1c47ddd6851
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_c818f1c47ddd6851

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromCols_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_6bdcac4b9cef920c
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_6bdcac4b9cef920c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.fromCols_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_8e630966d9a258ca
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_8e630966d9a258ca
