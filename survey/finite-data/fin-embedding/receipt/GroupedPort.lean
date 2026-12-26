import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Tuple.Embedding
import Replay
set_option linter.unusedVariables false


namespace Peanlib.FinTableBase

abbrev NEx (P : Nat  →  Prop) := (∀  x, P x  →  False)  →  False
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀  i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀  a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀  i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y  ↔  x ≤ y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y  ↔  x < y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m) (he : m*a+r=m*b+s) : a=b  ∧  r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.FinTableBase






namespace Peanlib.FinTupleIndex
open Peanlib.FinTableBase
abbrev SubGraph (a b d:Nat) := NPair (NLe a b → a+d=b) (NLe b a → d=0)
abbrev GrowLaw := ∀  m n i,NLt i m → NLt i (m+n)
abbrev RightLowLaw := ∀  m i,NLe m (m+i)
abbrev RightBoundLaw := ∀  m n i,NLt i n → NLt (m+i) (m+n)
abbrev OffsetLaw := ∀  m i d,SubGraph m (m+i) d → d=i
abbrev NotLtLaw := ∀  a b,¬NLt a b → NLe b a
abbrev LeNotLtLaw := ∀  a b,NLe a b → NLt b a → False
abbrev LtNotEqLaw := ∀  a b,NLt a b → a=b → False
abbrev RevLeftLaw := ∀  m n i x y,(i+1)+x=m+n → (i+1)+y=n → x=m+y
abbrev RevRightLaw := ∀  m n i j x y,n+j=i → (i+1)+x=m+n → (j+1)+y=m → x=y
abbrev SubBoundLaw := ∀  m n i d,m+d=i → NLt i (m+n) → NLt d n
abbrev LastLaw := ∀  n i,NLe n i → NLt i (n+1) → i=n
abbrev Cert := NPair GrowLaw (NPair RightLowLaw (NPair RightBoundLaw (NPair OffsetLaw (NPair NotLtLaw
  (NPair LeNotLtLaw (NPair LtNotEqLaw (NPair RevLeftLaw (NPair RevRightLaw (NPair SubBoundLaw LastLaw)))))))))
theorem grow (cert:Cert) : GrowLaw := fun m n i h no=>cert (fun law _=>law m n i h no)
theorem rightLow (cert:Cert) : RightLowLaw := fun m i no=>cert (fun _ r=>r (fun law _=>law m i no))
theorem rightBound (cert:Cert) : RightBoundLaw := fun m n i h no=>cert (fun _ r=>r (fun _ r=>r (fun law _=>law m n i h no)))
theorem offset (cert:Cert) : OffsetLaw := fun m i d h=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m i d h)))))
theorem notLt (cert:Cert) : NotLtLaw := fun a b h no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h no)))))
theorem leNotLt (cert:Cert) : LeNotLtLaw := fun a b h g=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h g))))))
theorem ltNotEq (cert:Cert) : LtNotEqLaw := fun a b h e=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h e)))))))
theorem revLeft (cert:Cert) : RevLeftLaw := fun m n i x y h k=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m n i x y h k)))))))))
theorem revRight (cert:Cert) : RevRightLaw := fun m n i j x y h k l=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m n i j x y h k l))))))))))
theorem subBound (cert:Cert) : SubBoundLaw := fun m n i d h k no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law m n i d h k no))))))))))
theorem lastIndex (cert:Cert) : LastLaw := fun n i h k=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law n i h k)))))))))))
theorem subZero {x y:Nat} (h:x ≤ y) : x-y=0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))
theorem addSub {x y:Nat} (h:x ≤ y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem subCode (a b:Nat) : SubGraph a b (b-a) := fun no=>no (fun h=>addSub ((nLeIff _ _).mp h)) (fun h=>subZero ((nLeIff _ _).mp h))
theorem subBoundCF {m n i:Nat} (hm:m ≤ i) (hi:i < m+n) : i-m < n := by
  apply Nat.lt_of_not_ge
  intro h
  have e := Nat.add_le_add_left h m
  rw [addSub hm] at e
  exact Nat.not_lt_of_ge e hi
def rightIndex {m n:Nat} (i:Fin (m+n)) (h:m ≤ i.val) : Fin n := ⟨i.val-m,subBoundCF h i.isLt⟩
theorem leftEq {m n:Nat} (i:Fin (m+n)) (h:i.val < m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
theorem rightEq {m n:Nat} (i:Fin (m+n)) (h:m ≤ i.val) : Fin.natAdd m (rightIndex i h)=i := Fin.eq_of_val_eq (addSub h)
def addCasesCF {m n:Nat} {motive:Fin (m+n) → Sort u}
    (left:∀  i,motive (Fin.castAdd n i)) (right:∀  i,motive (Fin.natAdd m i)) (i:Fin (m+n)) : motive i :=
  if h:i.val < m then (leftEq i h) ▸ left (i.castLT h)
  else (rightEq i (Nat.le_of_not_lt h)) ▸ right (rightIndex i (Nat.le_of_not_lt h))
def appendCF {m n:Nat} {α:Sort u} (f:Fin m → α) (g:Fin n → α) (i:Fin (m+n)) : α :=
  @addCasesCF m n (fun _=>α) f g i
theorem transportConst {α:Sort u} {β:Sort v} {a b:α} (h:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b h)=x := by cases h; rfl
theorem transportDep {α:Sort u} {β:α → Sort v} {a b:α} (h:a=b) (f:∀  a,β a) : (h ▸ f a : β b)=f b := by cases h; rfl
theorem appendLeft (cert:Cert) {m n:Nat} {α:Sort u} (f:Fin m → α) (g:Fin n → α) (i:Fin m) :
    appendCF f g (Fin.castAdd n i)=f i := by
  let q : Fin (m+n) := ⟨i.val,(nLtIff _ _).mp (grow cert m n i.val ((nLtIff _ _).mpr i.isLt))⟩
  have e : q=Fin.castAdd n i := Fin.eq_of_val_eq rfl
  have h : appendCF f g q=f i := by
    unfold appendCF addCasesCF
    rw [dif_pos (show q.val < m from i.isLt)]
    rfl
  exact e ▸ h
theorem appendRight (cert:Cert) {m n:Nat} {α:Sort u} (f:Fin m → α) (g:Fin n → α) (i:Fin n) :
    appendCF f g (Fin.natAdd m i)=g i := by
  let q := Fin.natAdd m i
  have ge : NLe m q.val := rightLow cert m i.val
  have h : ¬q.val < m := fun h=>leNotLt cert m q.val ge ((nLtIff _ _).mpr h)
  have e : rightIndex q (Nat.le_of_not_lt h)=i := Fin.eq_of_val_eq (offset cert m i.val (q.val-m) (subCode m (m+i.val)))
  change appendCF f g q=g i
  unfold appendCF addCasesCF
  rw [dif_neg h]
  exact (transportConst _ _).trans (congrArg g e)
theorem recompose (cert:Cert) {m n:Nat} {α:Fin (m+n) → Sort u} (v:∀  i,α i) (i:Fin (m+n)) :
    addCasesCF (fun j=>v (Fin.castAdd n j)) (fun j=>v (Fin.natAdd m j)) i=v i := by
  by_cases h:i.val < m
  · unfold addCasesCF
    rw [dif_pos h]
    exact transportDep (leftEq i h) v
  · have ge := notLt cert i.val m (fun hh=>h ((nLtIff _ _).mp hh))
    have hf : ¬i.val < m := fun hh=>leNotLt cert m i.val ge ((nLtIff _ _).mpr hh)
    unfold addCasesCF
    rw [dif_neg hf]
    exact transportDep (rightEq i (Nat.le_of_not_lt hf)) v
theorem appendRev (cert:Cert) {m n:Nat} {α:Sort u} (xs:Fin m → α) (ys:Fin n → α) (i:Fin (m+n)) :
    appendCF xs ys i.rev=appendCF (ys∘Fin.rev) (xs∘Fin.rev) (i.cast (Nat.add_comm m n)) := by
  by_cases h:i.val < n
  · let j : Fin n := ⟨i.val,h⟩
    have e : i.cast (Nat.add_comm m n)=Fin.castAdd m j := Fin.eq_of_val_eq rfl
    have hi : (i.val+1)+i.rev.val=m+n := addSub (Nat.succ_le_of_lt i.isLt)
    have hj : (i.val+1)+j.rev.val=n := addSub (Nat.succ_le_of_lt h)
    have er : i.rev=Fin.natAdd m j.rev := Fin.eq_of_val_eq (revLeft cert m n i.val i.rev.val j.rev.val hi hj)
    rw [er,e,appendRight cert,appendLeft cert]
    rfl
  · have gn : NLe n i.val := notLt cert i.val n (fun hh=>h ((nLtIff _ _).mp hh))
    have hn := (nLeIff _ _).mp gn
    have sum : n+(i.val-n)=i.val := addSub hn
    have hi' : i.val < n+m := (Nat.add_comm m n) ▸ i.isLt
    let j : Fin m := ⟨i.val-n,(nLtIff _ _).mp (subBound cert n m i.val (i.val-n) sum ((nLtIff _ _).mpr hi'))⟩
    have e : i.cast (Nat.add_comm m n)=Fin.natAdd n j := Fin.eq_of_val_eq sum.symm
    have hi : (i.val+1)+i.rev.val=m+n := addSub (Nat.succ_le_of_lt i.isLt)
    have hj : (j.val+1)+j.rev.val=m := addSub (Nat.succ_le_of_lt j.isLt)
    have er : i.rev=Fin.castAdd n j.rev := Fin.eq_of_val_eq (revRight cert m n i.val j.val i.rev.val j.rev.val sum hi hj)
    rw [er,e,appendLeft cert,appendRight cert]
    rfl
theorem contractEq (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α → α → α) (g:Fin (n+1) → α) (k:Fin n)
    (h:k.val=j.val) : Fin.contractNth j op g k=op (g k.castSucc) (g k.succ) := by
  have le : NLe j.val k.val := (nLeIff _ _).mpr (Nat.le_of_eq h.symm)
  have nh : ¬k.val < j.val := fun hh=>leNotLt cert j.val k.val le ((nLtIff _ _).mpr hh)
  unfold Fin.contractNth
  rw [if_neg nh,if_pos h]
theorem contractGt (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α → α → α) (g:Fin (n+1) → α) (k:Fin n)
    (h:j.val < k.val) : Fin.contractNth j op g k=g k.succ := by
  have le : NLe j.val k.val := (nLeIff _ _).mpr (Nat.le_of_lt h)
  have nh : ¬k.val < j.val := fun hh=>leNotLt cert j.val k.val le ((nLtIff _ _).mpr hh)
  have ne : k.val≠j.val := fun e=>ltNotEq cert j.val k.val ((nLtIff _ _).mpr h) e.symm
  unfold Fin.contractNth
  rw [if_neg nh,if_neg ne]
theorem contractNe (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α → α → α) (g:Fin (n+1) → α) (k:Fin n)
    (h:j.val≠k.val) : Fin.contractNth j op g k=g (j.succAbove k) := by
  by_cases hl:k.val < j.val
  · unfold Fin.contractNth Fin.succAbove
    rw [if_pos hl,if_pos (show k.castSucc < j from hl)]
  · have le := (nLeIff _ _).mp (notLt cert k.val j.val (fun hh=>hl ((nLtIff _ _).mp hh)))
    have gt := Nat.lt_of_le_of_ne le h
    rw [contractGt cert j op g k gt]
    unfold Fin.succAbove
    rw [if_neg (show ¬k.castSucc < j from hl)]
end Peanlib.FinTupleIndex






























open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.addCases levels) (mkConst `Peanlib.FinTupleIndex.addCasesCF levels) | throwError "kernel rejected Fin.addCases clone"
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.append levels) (mkConst `Peanlib.FinTupleIndex.appendCF levels) | throwError "kernel rejected Fin.append clone"
  pure ()


namespace Peanlib.FinTupleInsert
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
theorem snocCastSucc (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (p:∀  i:Fin n,α i.castSucc) (x:α (Fin.last n)) (i:Fin n) :
    Fin.snoc p x i.castSucc=p i := by
  let q : Fin (n+1) := ⟨i.val,(nLtIff _ _).mp (grow cert n 1 i.val ((nLtIff _ _).mpr i.isLt))⟩
  change Fin.snoc p x q=p i
  unfold Fin.snoc
  rw [dif_pos (show q.val < n from i.isLt)]
  rfl
def zeroCF (n:Nat) [NeZero n] : Fin n := ⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩
theorem snocZero (cert:Cert) {n:Nat} [NeZero n] {α:Fin (n+1) → Sort u} (p:∀  i:Fin n,α i.castSucc) (x:α (Fin.last n)) :
    Fin.snoc p x (zeroCF n).castSucc=p (zeroCF n) := snocCastSucc cert p x (zeroCF n)
theorem snocLast (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (p:∀  i:Fin n,α i.castSucc) (x:α (Fin.last n)) :
    Fin.snoc p x (Fin.last n)=x := by
  have h : ¬(Fin.last n).val < n := fun hn=>leNotLt cert n n ((nLeIff _ _).mpr (Nat.le_refl n)) ((nLtIff _ _).mpr hn)
  unfold Fin.snoc
  rw [dif_neg h]
  rfl
theorem snocCastAdd (cert:Cert) {n m:Nat} {α:Fin (n+m+1) → Sort u} (f:∀  i:Fin (n+m),α i.castSucc)
    (a:α (Fin.last (n+m))) (i:Fin n) : Fin.snoc f a (Fin.castAdd (m+1) i)=f (Fin.castAdd m i) := by
  have h : (Fin.castAdd (m+1) i).val < n+m := (nLtIff _ _).mp (grow cert n m i.val ((nLtIff _ _).mpr i.isLt))
  unfold Fin.snoc
  rw [dif_pos h]
  rfl
theorem predBoundNat {n k:Nat} (hp:0 < k) (hk:k < n+1) : k-1 < n := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ k => exact Nat.lt_of_succ_lt_succ hk
theorem predSplit {k:Nat} (hp:0 < k) : (k-1)+1=k := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ k => rfl
def belowIndex {n:Nat} (i j:Fin (n+1)) (h:j < i) : Fin n :=
  ⟨j.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩
def aboveIndex {n:Nat} (i j:Fin (n+1)) (h:i < j) : Fin n :=
  ⟨j.val-1,predBoundNat (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h) j.isLt⟩
theorem belowEq {n:Nat} (i j:Fin (n+1)) (h:j < i) : i.succAbove (belowIndex i j h)=j := by
  unfold Fin.succAbove
  rw [if_pos (show (belowIndex i j h).castSucc < i from h)]
  exact Fin.eq_of_val_eq rfl
theorem aboveEq {n:Nat} (i j:Fin (n+1)) (h:i < j) : i.succAbove (aboveIndex i j h)=j := by
  have split := predSplit (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)
  have hval : i.val < j.val := h
  have hval' : i.val<(j.val-1)+1 := Eq.mpr (congrArg (fun z=>i.val < z) split) hval
  have hi : i.val ≤ j.val-1 := Nat.le_of_lt_succ hval'
  unfold Fin.succAbove
  rw [if_neg (show ¬(aboveIndex i j h).castSucc < i from Nat.not_lt_of_ge hi)]
  exact Fin.eq_of_val_eq split
theorem aboveOfNe {n:Nat} (i j:Fin (n+1)) (h:j≠i) (hl:¬j < i) : i < j :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_gt hl) (fun e=>h (Fin.eq_of_val_eq e.symm))
def insertCF {n:Nat} {α:Fin (n+1) → Sort u} (i:Fin (n+1)) (x:α i) (p:∀  j:Fin n,α (i.succAbove j)) (j:Fin (n+1)) : α j :=
  if h:j=i then Eq.rec x h.symm
  else if hl:j < i then (belowEq i j hl) ▸ p (belowIndex i j hl)
  else (aboveEq i j (aboveOfNe i j h hl)) ▸ p (aboveIndex i j (aboveOfNe i j h hl))
theorem insertBelow (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (i j:Fin (n+1)) (h:j < i) (x:α i) (p:∀  k:Fin n,α (i.succAbove k)) :
    insertCF i x p j=(belowEq i j h) ▸ p (belowIndex i j h) := by
  have ne : j≠i := fun e=>ltNotEq cert j.val i.val ((nLtIff _ _).mpr h) (congrArg Fin.val e)
  unfold insertCF
  rw [dif_neg ne,dif_pos h]
theorem insertAbove (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (i j:Fin (n+1)) (h:i < j) (x:α i) (p:∀  k:Fin n,α (i.succAbove k)) :
    insertCF i x p j=(aboveEq i j h) ▸ p (aboveIndex i j h) := by
  have ne : j≠i := fun e=>ltNotEq cert i.val j.val ((nLtIff _ _).mpr h) (congrArg Fin.val e.symm)
  have nh : ¬j < i := fun e=>leNotLt cert i.val j.val ((nLeIff _ _).mpr (Nat.le_of_lt h)) ((nLtIff _ _).mpr e)
  unfold insertCF
  rw [dif_neg ne,dif_neg nh]
theorem transportIndex {n:Nat} {α:Fin (n+1) → Sort u} (i:Fin (n+1)) (p:∀  j:Fin n,α (i.succAbove j)) {k j:Fin n}
    (e:k=j) (h:i.succAbove k=i.succAbove j) : (h ▸ p k : α (i.succAbove j))=p j := by cases e; rfl
theorem insertSuccAbove (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (i:Fin (n+1)) (x:α i) (p:∀  j:Fin n,α (i.succAbove j)) (j:Fin n) :
    insertCF i x p (i.succAbove j)=p j := by
  by_cases h:j.val < i.val
  · have hs : i.succAbove j=j.castSucc := if_pos (show j.castSucc < i from h)
    have hb : i.succAbove j < i := hs.symm ▸ h
    rw [insertBelow cert i (i.succAbove j) hb x p]
    have ev : (i.succAbove j).val=j.val := congrArg Fin.val hs
    have ej : belowIndex i (i.succAbove j) hb=j := Fin.eq_of_val_eq ev
    exact transportIndex i p ej (belowEq i (i.succAbove j) hb)
  · have ge := (nLeIff _ _).mp (notLt cert j.val i.val (fun hh=>h ((nLtIff _ _).mp hh)))
    have hs : i.succAbove j=j.succ := if_neg (show ¬j.castSucc < i from h)
    have hb : i < i.succAbove j := hs.symm ▸ Nat.lt_succ_of_le ge
    rw [insertAbove cert i (i.succAbove j) hb x p]
    have ej : aboveIndex i (i.succAbove j) hb=j := Fin.eq_of_val_eq ((congrArg (fun k:Fin (n+1)=>k.val-1) hs).trans rfl)
    exact transportIndex i p ej (aboveEq i (i.succAbove j) hb)
end Peanlib.FinTupleInsert

















open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.insertNth levels) (mkConst `Peanlib.FinTupleInsert.insertCF levels) | throwError "kernel rejected insertNth clone"
  pure ()






namespace Peanlib.FinTupleCons
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1) → Sort u) (i:Nat) := (hi:i < n+1) → C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1) → Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1) → Sort u} (zero:C (zeroAt n)) (step:∀  i:Fin n,C i.castSucc → C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i < n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i < n+1) → NatBelow C i → C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1) → Sort u} (zero:C (zeroAt n)) (step:∀  i:Fin n,C i.castSucc → C i.succ)
    (i:Nat) (hi:i < n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1) → Sort u} (zero:C (zeroAt n)) (step:∀  i:Fin n,C i.castSucc → C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1) → Sort u} (x:α (zeroAt n)) (p:∀  i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i
theorem consSucc (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (x:α (zeroAt n)) (p:∀  i:Fin n,α i.succ) (i:Fin n) :
    consCF x p i.succ=p i := by
  have hb := (nLtIff _ _).mp (rightBound cert 1 n i.val ((nLtIff _ _).mpr i.isLt))
  have hb' : i.val+1 < n+1 := Eq.mp (congrArg (fun z=>z < n+1) (Nat.add_comm 1 i.val)) ((Nat.add_comm 1 n) ▸ hb)
  let q : Fin (n+1) := ⟨i.val+1,hb'⟩
  change consCF x p q=p i
  rfl
theorem consZero (cert:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (x:α (zeroAt n)) (p:∀  i:Fin n,α i.succ) : consCF x p (zeroAt n)=x := by
  have hb := (nLtIff _ _).mp (grow cert 1 n 0 ((nLtIff _ _).mpr (Nat.succ_pos 0)))
  let q : Fin (n+1) := ⟨0,(Nat.add_comm 1 n) ▸ hb⟩
  change consCF x p q=x
  rfl
theorem consOne (cert:Cert) {n:Nat} {α:Fin (n+2) → Sort u} (x:α (zeroAt (n+1))) (p:∀  i:Fin (n+1),α i.succ) :
    consCF x p (zeroAt n).succ=p (zeroAt n) := consSucc cert x p (zeroAt n)
theorem consLast (cert:Cert) {n:Nat} {α:Fin (n+2) → Sort u} (x:α (zeroAt (n+1))) (p:∀  i:Fin (n+1),α i.succ) :
    consCF x p (Fin.last (n+1))=p (Fin.last n) := consSucc cert x p (Fin.last n)
end Peanlib.FinTupleCons









open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.cons levels) (mkConst `Peanlib.FinTupleCons.consCF levels) | throwError "kernel rejected Fin.cons clone"
  pure ()





namespace Peanlib.FinTuplePartitions
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTupleCons
theorem addPartition (c:Cert) {m n:Nat} (i:Fin (m+n)) : (∃  j:Fin m, Fin.castAdd n j=i)  ∨  ∃  j:Fin n, Fin.natAdd m j=i := by
  by_cases h:i.val < m
  · exact Or.inl ⟨i.castLT h,leftEq i h⟩
  · have ge := (nLeIff _ _).mp (notLt c i.val m (fun h'=>h ((nLtIff _ _).mp h')))
    let j:Fin n := ⟨i.val-m,(nLtIff _ _).mp (subBound c m n i.val (i.val-m) (addSub ge) ((nLtIff _ _).mpr i.isLt))⟩
    exact Or.inr ⟨j,Fin.eq_of_val_eq (addSub ge)⟩
theorem lastPartition (c:Cert) {n:Nat} (i:Fin (n+1)) : i=Fin.last n  ∨  ∃  j:Fin n, j.castSucc=i := by
  by_cases h:i.val < n
  · exact Or.inr ⟨⟨i.val,h⟩,Fin.eq_of_val_eq rfl⟩
  · have ge := notLt c i.val n (fun h'=>h ((nLtIff _ _).mp h'))
    exact Or.inl (Fin.eq_of_val_eq (lastIndex c n i.val ge ((nLtIff _ _).mpr i.isLt)))
theorem holePartition (c:Cert) {n:Nat} (p i:Fin (n+1)) : i=p  ∨  ∃  j:Fin n, i=p.succAbove j := by
  by_cases e:i=p
  · exact Or.inl e
  · by_cases h:i < p
    · exact Or.inr ⟨belowIndex p i h,(belowEq p i h).symm⟩
    · have ge := (nLeIff _ _).mp (notLt c i.val p.val (fun h'=>h ((nLtIff _ _).mp h')))
      have hp : p < i := Nat.lt_of_le_of_ne ge (fun h'=>e (Fin.eq_of_val_eq h'.symm))
      exact Or.inr ⟨aboveIndex p i hp,(aboveEq p i hp).symm⟩
theorem forallAdd (c:Cert) {m n:Nat} (P:Fin (m+n) → Prop) :
    (∀  i,P i)  ↔  (∀  i:Fin m,P (Fin.castAdd n i))  ∧  (∀  i:Fin n,P (Fin.natAdd m i)) := by
  constructor
  · intro h; exact ⟨fun i=>h _,fun i=>h _⟩
  · intro h i
    cases addPartition c i with
    | inl h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.1 j
    | inr h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.2 j
theorem forallLast (c:Cert) {n:Nat} (P:Fin (n+1) → Prop) :
    (∀  i,P i)  ↔  P (Fin.last n)  ∧  ∀  i:Fin n,P i.castSucc := by
  constructor
  · intro h; exact ⟨h _,fun i=>h _⟩
  · intro h i
    cases lastPartition c i with
    | inl e => exact e.symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.2 j
theorem existsLast (c:Cert) {n:Nat} (P:Fin (n+1) → Prop) :
    (∃  i,P i)  ↔  P (Fin.last n)  ∨  ∃  i:Fin n,P i.castSucc := by
  constructor
  · intro h; obtain ⟨i,hi⟩:=h
    cases lastPartition c i with
    | inl e => exact Or.inl (e ▸ hi)
    | inr h' => obtain ⟨j,e⟩:=h'; exact Or.inr ⟨j,e.symm ▸ hi⟩
  · intro h; cases h with
    | inl h' => exact ⟨_,h'⟩
    | inr h' => obtain ⟨j,hj⟩:=h'; exact ⟨_,hj⟩
theorem forallHole (c:Cert) {n:Nat} (P:Fin (n+1) → Prop) (p:Fin (n+1)) :
    (∀  i,P i)  ↔  P p  ∧  ∀  i,P (p.succAbove i) := by
  constructor
  · intro h; exact ⟨h _,fun i=>h _⟩
  · intro h i
    cases holePartition c p i with
    | inl e => exact e.symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e.symm ▸ h.2 j
theorem existsHole (c:Cert) {n:Nat} (P:Fin (n+1) → Prop) (p:Fin (n+1)) :
    (∃  i,P i)  ↔  P p  ∨  ∃  i,P (p.succAbove i) := by
  constructor
  · intro h; obtain ⟨i,hi⟩:=h
    cases holePartition c p i with
    | inl e => exact Or.inl (e ▸ hi)
    | inr h' => obtain ⟨j,e⟩:=h'; exact Or.inr ⟨j,e ▸ hi⟩
  · intro h; cases h with
    | inl h' => exact ⟨_,h'⟩
    | inr h' => obtain ⟨j,hj⟩:=h'; exact ⟨_,hj⟩
theorem consLeft (c:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (x:∀  i:Fin n,α i.succ) :
    Function.Injective (fun a=>consCF a x) := by
  intro a b h
  have e := congrArg (fun f=>f (zeroAt n)) h
  exact (consZero c a x).symm.trans (e.trans (consZero c b x))
theorem snocRight (c:Cert) {n:Nat} {α:Fin (n+1) → Sort u} (x:∀  i:Fin n,α i.castSucc) :
    Function.Injective (Fin.snoc x) := by
  intro a b h
  have e := congrArg (fun f=>f (Fin.last n)) h
  exact (snocLast c x a).symm.trans (e.trans (snocLast c x b))
end Peanlib.FinTuplePartitions












namespace Peanlib.FinTupleInjective
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTuplePartitions
open Peanlib.FinTupleCons
theorem castInjective {m n:Nat} (i j:Fin m) (h:Fin.castAdd n i=Fin.castAdd n j) : i=j :=
  Fin.eq_of_val_eq (congrArg (fun a:Fin (m+n)=>a.val) h)
theorem natAddInjective (c:Cert) {m n:Nat} (i j:Fin n) (h:Fin.natAdd m i=Fin.natAdd m j) : i=j :=
  let e : m+i.val=m+j.val := congrArg (fun a:Fin (m+n)=>a.val) h
  have ei := offset c m i.val (m+i.val-m) (subCode m (m+i.val))
  have ej := offset c m j.val (m+j.val-m) (subCode m (m+j.val))
  Fin.eq_of_val_eq (ei.symm.trans ((congrArg (fun z=>z-m) e).trans ej))
theorem castNeNatAdd (c:Cert) {m n:Nat} (i:Fin m) (j:Fin n) : Fin.castAdd n i≠Fin.natAdd m j := by
  intro e
  have h : i.val=m+j.val := congrArg (fun a:Fin (m+n)=>a.val) e
  exact leNotLt c m (m+j.val) (rightLow c m j.val) ((nLtIff _ _).mpr (Eq.mp (congrArg (fun z=>z < m) h) i.isLt))
theorem appendInjective (c:Cert) {m n:Nat} {α:Sort u} (f:Fin m → α) (g:Fin n → α) :
    Function.Injective (appendCF f g)  ↔  Function.Injective f  ∧  Function.Injective g  ∧  ∀  i j,f i≠g j := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j e
      exact castInjective i j (h ((appendLeft c f g i).trans (e.trans (appendLeft c f g j).symm)))
    · intro i j e
      exact natAddInjective c i j (h ((appendRight c f g i).trans (e.trans (appendRight c f g j).symm)))
    · intro i j e
      exact castNeNatAdd c i j (h ((appendLeft c f g i).trans (e.trans (appendRight c f g j).symm)))
  · intro h i j e
    cases addPartition c i with
    | inl hi =>
      obtain ⟨a,ha⟩:=hi
      cases addPartition c j with
      | inl hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.castAdd n a)=appendCF f g (Fin.castAdd n b) := ha.symm ▸ hb.symm ▸ e
        have hab := h.1 ((appendLeft c f g a).symm.trans (eq.trans (appendLeft c f g b)))
        exact ha.symm.trans ((congrArg (Fin.castAdd n) hab).trans hb)
      | inr hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.castAdd n a)=appendCF f g (Fin.natAdd m b) := ha.symm ▸ hb.symm ▸ e
        exact False.elim (h.2.2 a b ((appendLeft c f g a).symm.trans (eq.trans (appendRight c f g b))))
    | inr hi =>
      obtain ⟨a,ha⟩:=hi
      cases addPartition c j with
      | inl hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.natAdd m a)=appendCF f g (Fin.castAdd n b) := ha.symm ▸ hb.symm ▸ e
        exact False.elim (h.2.2 b a ((appendLeft c f g b).symm.trans (eq.symm.trans (appendRight c f g a))))
      | inr hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.natAdd m a)=appendCF f g (Fin.natAdd m b) := ha.symm ▸ hb.symm ▸ e
        have hab := h.2.1 ((appendRight c f g a).symm.trans (eq.trans (appendRight c f g b)))
        exact ha.symm.trans ((congrArg (Fin.natAdd m) hab).trans hb)
theorem zeroPartition (_c:Cert) {n:Nat} (i:Fin (n+1)) : i=zeroAt n  ∨  ∃  j:Fin n,i=j.succ := by
  by_cases h:i.val=0
  · exact Or.inl (Fin.eq_of_val_eq h)
  · have hp := Nat.pos_of_ne_zero h
    let j:Fin n := ⟨i.val-1,predBoundNat hp i.isLt⟩
    exact Or.inr ⟨j,Fin.eq_of_val_eq (predSplit hp).symm⟩
theorem zeroNeSucc (c:Cert) {n:Nat} (i:Fin n) : zeroAt n≠i.succ := by
  intro h
  exact ltNotEq c 0 (i.val+1) ((nLtIff _ _).mpr (Nat.succ_pos _)) (congrArg Fin.val h)
theorem consInjective (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n → α)
    (h0:¬∃  i,x i=x0) (hx:Function.Injective x) : Function.Injective (@consCF n (fun _=>α) x0 x) := by
  intro i j e
  cases zeroPartition c i with
  | inl a =>
    cases zeroPartition c j with
    | inl b => exact a.trans b.symm
    | inr h =>
      obtain ⟨k,hk⟩:=h
      have eq : @consCF n (fun _=>α) x0 x (zeroAt n)=@consCF n (fun _=>α) x0 x k.succ := a ▸ hk ▸ e
      exact False.elim (h0 ⟨k,(@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.symm.trans (@consZero c n (fun _=>α) x0 x))⟩)
  | inr h =>
    obtain ⟨k,hk⟩:=h
    cases zeroPartition c j with
    | inl b =>
      have eq : @consCF n (fun _=>α) x0 x k.succ=@consCF n (fun _=>α) x0 x (zeroAt n) := hk ▸ b ▸ e
      exact False.elim (h0 ⟨k,(@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.trans (@consZero c n (fun _=>α) x0 x))⟩)
    | inr h' =>
      obtain ⟨l,hl⟩:=h'
      have eq : @consCF n (fun _=>α) x0 x k.succ=@consCF n (fun _=>α) x0 x l.succ := hk ▸ hl ▸ e
      have hkl := hx ((@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.trans (@consSucc c n (fun _=>α) x0 x l)))
      exact hk.trans ((congrArg Fin.succ hkl).trans hl.symm)
theorem consInjectiveIff (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n → α) :
    Function.Injective (@consCF n (fun _=>α) x0 x)  ↔  (¬∃  i,x i=x0)  ∧  Function.Injective x := by
  constructor
  · intro h
    constructor
    · intro hh
      obtain ⟨i,hi⟩:=hh
      exact zeroNeSucc c i (h ((@consZero c n (fun _=>α) x0 x).trans (hi.symm.trans (@consSucc c n (fun _=>α) x0 x i).symm)))
    · intro i j e
      have h' := h ((@consSucc c n (fun _=>α) x0 x i).trans (e.trans (@consSucc c n (fun _=>α) x0 x j).symm))
      exact Fin.eq_of_val_eq (Nat.succ.inj (congrArg (fun k:Fin (n+1)=>k.val) h'))
  · intro h; exact consInjective c x0 x h.1 h.2
end Peanlib.FinTupleInjective















namespace Peanlib.FinTupleSnocInjective
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTuplePartitions
theorem castNeLast (c:Cert) {n:Nat} (i:Fin n) : i.castSucc≠Fin.last n := by
  intro h
  exact ltNotEq c i.val n ((nLtIff _ _).mpr i.isLt) (congrArg Fin.val h)
theorem snocInjective (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n → α)
    (hx:Function.Injective x) (h0:¬∃  i,x i=x0) : Function.Injective (@Fin.snoc n (fun _=>α) x x0) := by
  intro i j e
  cases lastPartition c i with
  | inl a =>
    cases lastPartition c j with
    | inl b => exact a.trans b.symm
    | inr h =>
      obtain ⟨k,hk⟩:=h
      have eq : @Fin.snoc n (fun _=>α) x x0 (Fin.last n)=@Fin.snoc n (fun _=>α) x x0 k.castSucc := a ▸ hk.symm ▸ e
      exact False.elim (h0 ⟨k,(@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.symm.trans (@snocLast c n (fun _=>α) x x0))⟩)
  | inr h =>
    obtain ⟨k,hk⟩:=h
    cases lastPartition c j with
    | inl b =>
      have eq : @Fin.snoc n (fun _=>α) x x0 k.castSucc=@Fin.snoc n (fun _=>α) x x0 (Fin.last n) := hk.symm ▸ b ▸ e
      exact False.elim (h0 ⟨k,(@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.trans (@snocLast c n (fun _=>α) x x0))⟩)
    | inr h' =>
      obtain ⟨l,hl⟩:=h'
      have eq : @Fin.snoc n (fun _=>α) x x0 k.castSucc=@Fin.snoc n (fun _=>α) x x0 l.castSucc := hk.symm ▸ hl.symm ▸ e
      have hkl := hx ((@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.trans (@snocCastSucc c n (fun _=>α) x x0 l)))
      exact hk.symm.trans ((congrArg Fin.castSucc hkl).trans hl)
theorem snocInjectiveIff (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n → α) :
    Function.Injective (@Fin.snoc n (fun _=>α) x x0)  ↔  Function.Injective x  ∧  (¬∃  i,x i=x0) := by
  constructor
  · intro h
    constructor
    · intro i j e
      have h' := h ((@snocCastSucc c n (fun _=>α) x x0 i).trans (e.trans (@snocCastSucc c n (fun _=>α) x x0 j).symm))
      exact Fin.eq_of_val_eq (congrArg (fun k:Fin (n+1)=>k.val) h')
    · intro hh
      obtain ⟨i,hi⟩:=hh
      exact castNeLast c i (h ((@snocCastSucc c n (fun _=>α) x x0 i).trans (hi.trans (@snocLast c n (fun _=>α) x x0).symm)))
  · intro h; exact snocInjective c x0 x h.1 h.2
end Peanlib.FinTupleSnocInjective




namespace Peanlib.FinEmbeddingExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleInsert
open Peanlib.FinTupleCons Peanlib.FinTupleInjective Peanlib.FinTupleSnocInjective
universe u
abbrev C := Peanlib.FinTupleIndex.Cert
def succCode (c:C) {n:Nat} (i:Fin n) : Fin (n+1) :=
  ⟨i.val+1, (Nat.add_comm 1 n) ▸ ((Nat.add_comm 1 i.val) ▸ ((nLtIff _ _).mp (rightBound c 1 n i.val ((nLtIff _ _).mpr i.isLt))))⟩
def tailEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin (n+1)↪A) : Fin n↪A :=
  ⟨fun i=>x (succCode c i),fun _ _ h=>Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val (x.injective h)))⟩
def consEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) : Fin (n+1)↪A :=
  ⟨Peanlib.FinTupleCons.consCF a x,(consInjectiveIff c a x).mpr ⟨h,x.injective⟩⟩
def snocEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) : Fin (n+1)↪A :=
  ⟨Fin.snoc (α:=fun _=>A) x a,snocInjective c a x x.injective h⟩
abbrev DisjointCF {A:Type u} {m n:Nat} (x:Fin m↪A) (y:Fin n↪A) : Prop :=
  ∀ ⦃s:A→Prop⦄, (∀ a,s a→∃ i,x i=a)→(∀ a,s a→∃ j,y j=a)→∀ a,s a→False
theorem disjointFiniteCF {A:Type u} {m n:Nat} (x:Fin m↪A) (y:Fin n↪A) :
    DisjointCF x y ↔ (∀ i j,x i≠y j) := by
  constructor
  · intro h i j e
    exact h (s:=fun a=>a=x i)
      (fun a ha=>⟨i,ha.symm⟩)
      (fun a ha=>⟨j,e.symm.trans ha.symm⟩) (x i) rfl
  · intro h s hx hy a ha
    obtain ⟨i,e⟩:=hx a ha
    obtain ⟨j,g⟩:=hy a ha
    exact h i j (e.trans g.symm)
def appendEmbCF (c:C) {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y) : Fin (m+n)↪A :=
  ⟨appendCF x y,(appendInjective c x y).mpr ⟨x.injective,y.injective,(disjointFiniteCF x y).mp h⟩⟩
theorem coeTailPA (c:C) {A:Type u} {n:Nat} (x:Fin (n+1)↪A) : (tailEmbCF c x).toFun=(fun i=>x i.succ) :=
  Eq.refl (tailEmbCF c x).toFun
theorem coeConsPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    (consEmbCF c x h).toFun=Peanlib.FinTupleCons.consCF a x :=
  Eq.refl (consEmbCF c x h).toFun
theorem tailConsPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    tailEmbCF c (consEmbCF c x h)=x :=
  Eq.refl (tailEmbCF c (consEmbCF c x h))
theorem coeSnocPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    (snocEmbCF c x h).toFun=Fin.snoc (α:=fun _=>A) x a :=
  Eq.refl (snocEmbCF c x h).toFun
theorem coeAppendPA (c:C) {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y) :
    (appendEmbCF c h).toFun=appendCF x y :=
  Eq.refl (appendEmbCF c h).toFun

def finZero : Fin 2 := ⟨0,Nat.succ_pos 1⟩
def finOne : Fin 2 := ⟨1,Nat.lt_succ_self 1⟩
theorem zeroNeOnePA (c:C) : finZero≠finOne := fun e=>ltNotEq c 0 1 ((nLtIff _ _).mpr (Nat.succ_pos 0)) (congrArg Fin.val e)
theorem finTwoCasesPA (c:C) (i:Fin 2) : i=finZero∨i=finOne := by
  by_cases h:i.val=0
  · exact Or.inl (Fin.eq_of_val_eq h)
  · have hi:1≤i.val:=Nat.pos_of_ne_zero h
    exact Or.inr (Fin.eq_of_val_eq (lastIndex c 1 i.val ((nLeIff _ _).mpr hi) ((nLtIff _ _).mpr i.isLt)))
def twoEmbCF (c:C) {A:Type u} {a b:A} (h:a≠b) : Fin 2↪A := by
  refine ⟨fun i=>if i=finZero then a else b,?_⟩
  intro i j e
  cases finTwoCasesPA c i with
  | inl hi=>cases finTwoCasesPA c j with
    | inl hj=>exact hi.trans hj.symm
    | inr hj=>
      cases hi
      cases hj
      exact False.elim (h ((if_pos rfl).symm.trans (e.trans (if_neg (fun e=>zeroNeOnePA c e.symm)))))
  | inr hi=>cases finTwoCasesPA c j with
    | inr hj=>exact hi.trans hj.symm
    | inl hj=>
      cases hi
      cases hj
      exact False.elim (h ((if_pos rfl).symm.trans (e.symm.trans (if_neg (fun e=>zeroNeOnePA c e.symm)))))
theorem twoZeroPA (c:C) {A:Type u} {a b:A} (h:a≠b) : twoEmbCF c h finZero=a := by
  change (if finZero=finZero then a else b)=a
  exact if_pos rfl
theorem twoOnePA (c:C) {A:Type u} {a b:A} (h:a≠b) : twoEmbCF c h finOne=b := by
  change (if finOne=finZero then a else b)=b
  exact if_neg (fun e=>zeroNeOnePA c e.symm)
end Peanlib.FinEmbeddingExact

universe u v
open Peanlib.FinEmbeddingExact

namespace Peanlib.ScopeListSum
theorem scopeExact_tuple_skip_f60e24317b50c77a : ∀ {A:Type u} {n:Nat} (x:Fin (n+1)↪A),(tailEmbCF Replay.exportedNegative x).toFun=(fun i:Fin n=>x i.succ) := by
  intro A n x
  exact coeTailPA Replay.exportedNegative x

theorem scopeExact_tuple_skip_55a1426deb5807a2 : ∀ {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a),(consEmbCF Replay.exportedNegative x h).toFun=Peanlib.FinTupleCons.consCF a x := by
  intro A n x a h
  exact coeConsPA Replay.exportedNegative x h

theorem scopeExact_tuple_skip_4be166acebdb97e9 : ∀ {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a),tailEmbCF Replay.exportedNegative (consEmbCF Replay.exportedNegative x h)=x := by
  intro A n x a h
  exact tailConsPA Replay.exportedNegative x h

theorem scopeExact_tuple_skip_85357c26ff142369 : ∀ {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a),(snocEmbCF Replay.exportedNegative x h).toFun=Fin.snoc (α:=fun _=>A) x a := by
  intro A n x a h
  exact coeSnocPA Replay.exportedNegative x h

theorem scopeExact_tuple_skip_db64f99ab9e14981 : ∀ {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y),(appendEmbCF Replay.exportedNegative h).toFun=Peanlib.FinTupleIndex.appendCF x y := by
  intro A m n x y h
  exact coeAppendPA Replay.exportedNegative h

theorem scopeExact_tuple_skip_8171e1a27e12965a : ∀ {A:Type u} {a b:A} (h:a≠b),twoEmbCF Replay.exportedNegative h finZero=a := by
  intro A a b h
  exact twoZeroPA Replay.exportedNegative h

theorem scopeExact_tuple_skip_8f4b7203aab00934 : ∀ {A:Type u} {a b:A} (h:a≠b),twoEmbCF Replay.exportedNegative h finOne=b := by
  intro A a b h
  exact twoOnePA Replay.exportedNegative h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_f60e24317b50c77a
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_55a1426deb5807a2
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_4be166acebdb97e9
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_85357c26ff142369
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_db64f99ab9e14981
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8171e1a27e12965a
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8f4b7203aab00934

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_f60e24317b50c77a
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_f60e24317b50c77a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_55a1426deb5807a2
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_55a1426deb5807a2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.tail_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_4be166acebdb97e9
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_4be166acebdb97e9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_snoc
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_85357c26ff142369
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_85357c26ff142369

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_append
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_db64f99ab9e14981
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_db64f99ab9e14981

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Embedding.embFinTwo_apply_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_8171e1a27e12965a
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8171e1a27e12965a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Embedding.embFinTwo_apply_one
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_8f4b7203aab00934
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8f4b7203aab00934
