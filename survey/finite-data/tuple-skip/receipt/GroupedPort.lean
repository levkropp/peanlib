import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Tuple.Basic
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





-- Clean Fin.cons recursor reused from the prior finite structural tuple proof.
namespace Peanlib.FinTupleCons

def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i

end Peanlib.FinTupleCons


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

universe u v
open Peanlib.TupleSkip Peanlib.FinTupleCons

namespace Peanlib.ScopeListSum
theorem scopeExact_tuple_skip_cbc1c3a664d96eab : ∀ {n:Nat} {A:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:A i) (p:∀ j:Fin n,A (i.succAbove j)),Peanlib.FinTupleInsert.insertCF i x p i=x := by
  intro n A i x p
  exact insertSamePA Replay.exportedNegative i x p

theorem scopeExact_tuple_skip_44b4a7209435d94d : ∀ {n:Nat} {A:Fin (n+1)→Sort u} {p:Fin (n+1)} (x:∀ i:Fin n,A (p.succAbove i)),Function.Injective (fun y:A p=>Peanlib.FinTupleInsert.insertCF p y x) := by
  intro n A p x
  exact insertLeftInjPA Replay.exportedNegative x

theorem scopeExact_tuple_skip_490d315c0837b1b1 : ∀ {n:Nat} {A:Fin (n+1)→Sort u} (p:Fin (n+1)) (f:∀ i,A i) (i:Fin n),removeCF Replay.exportedNegative p f i=f (p.succAbove i) := by
  intro n A p f i
  exact removeApplyPA Replay.exportedNegative p f i

theorem scopeExact_tuple_skip_33c1a124a4db0a0f : ∀ {n:Nat} {A:Fin (n+1)→Sort u} (f:∀ i,A i),removeCF Replay.exportedNegative (zeroAt n) f=tailCF Replay.exportedNegative f := by
  intro n A f
  exact removeZeroPA Replay.exportedNegative f

theorem scopeExact_tuple_skip_43a3ca724559a0a4 : ∀ {A:Type u} {n:Nat} (i:Fin (n+1)) (a:A),removeCF Replay.exportedNegative (A:=fun _=>A) i (fun _=>a)=(fun _=>a) := by
  intro A n i a
  exact removeConstPA Replay.exportedNegative i a

theorem scopeExact_tuple_skip_bd47073645d55c62 : ∀ {n:Nat} {A:Fin (n+1)→Sort u} {q:∀ i,A i},tailCF Replay.exportedNegative (fun k=>q k)=(fun k:Fin n=>q k.succ) := by
  intro n A q
  exact tailDefPA Replay.exportedNegative

theorem scopeExact_tuple_skip_b6677c852ddd383d : ∀ {n:Nat} {A:Fin (n+1)→Sort u} (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),tailCF Replay.exportedNegative (consCF x p)=p := by
  intro n A x p
  exact tailConsPA Replay.exportedNegative x p

theorem scopeExact_tuple_skip_60ceda316de9f532 : ∀ {n:Nat} {A:Sort u} (x:A) (p:Fin n→A),consCF (α:=fun _=>A) x p ∘ succCF Replay.exportedNegative=p := by
  intro n A x p
  exact consCompPA Replay.exportedNegative x p

theorem scopeExact_tuple_skip_127596d89e81ac4b : ∀ {n:Nat} {A:Fin (n+1)→Sort u} {M:(∀ i,A i)→Sort v} (step:∀ (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),M (consCF x p)) (x:A (zeroAt n)) (p:∀ i:Fin n,A i.succ),step (consCF x p (zeroAt n)) (tailCF Replay.exportedNegative (consCF x p))=step x p := by
  intro n A M step x p
  exact consCasesComputePA Replay.exportedNegative step x p

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_cbc1c3a664d96eab
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_44b4a7209435d94d
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_490d315c0837b1b1
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_33c1a124a4db0a0f
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_43a3ca724559a0a4
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_bd47073645d55c62
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_b6677c852ddd383d
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_60ceda316de9f532
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_127596d89e81ac4b

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.insertNth_apply_same
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_cbc1c3a664d96eab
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_cbc1c3a664d96eab

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.insertNth_left_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_44b4a7209435d94d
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_44b4a7209435d94d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.removeNth_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_490d315c0837b1b1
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_490d315c0837b1b1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.removeNth_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_33c1a124a4db0a0f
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_33c1a124a4db0a0f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.removeNth_fun_const
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_43a3ca724559a0a4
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_43a3ca724559a0a4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.tail_def
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_bd47073645d55c62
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_bd47073645d55c62

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.tail_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_b6677c852ddd383d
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_b6677c852ddd383d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cons_comp_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_60ceda316de9f532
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_60ceda316de9f532

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.consCases_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_127596d89e81ac4b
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_127596d89e81ac4b
