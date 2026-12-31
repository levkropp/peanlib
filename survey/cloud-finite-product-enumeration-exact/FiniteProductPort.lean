import Replay
import Mathlib.Data.Finite.Prod
namespace Peanlib.CloudFiniteProduct
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)


abbrev rowSize (n A B:Nat) := (n+1)*A+(n+1)*B
abbrev BoundL := ∀ n A B a b:Nat,a<n+1→b<A→(A+B)*a+b<rowSize n A B
abbrev RankUnique := ∀ A B a b d e:Nat,b<A+B→e<A+B→
  (A+B)*a+b=(A+B)*d+e→a=d ∧ b=e

abbrev Cert := type_of% Replay.exportedNegative
theorem leftPA (c:Cert) : BoundL := by
  intro n A B a b ha hb
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro l rem
  exact deny ((nLtIff _ _).mp (l n A B a b ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb)))

theorem uniquePA (c:Cert) : RankUnique := by
  intro A B a b d e hb he eq
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ uniq
  exact uniq A B a b d e ((nLtIff _ _).mpr hb) ((nLtIff _ _).mpr he) eq (fun h1 h2=>deny ⟨h1,h2⟩)

theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem remSmall {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem splitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (splitCore hm n)

theorem productBound {m n a b:Nat} (ha:a<m) (hb:b<n) : n*a+b<m*n := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ k =>
    have h := leftPA Replay.exportedNegative k n 0 a b ha hb
    unfold rowSize at h
    rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero] at h
    exact h
theorem productUnique {n a b d e:Nat} (hb:b<n) (he:e<n) (h:n*a+b=n*d+e) : a=d ∧ b=e := by
  apply uniquePA Replay.exportedNegative n 0 a b d e
  · rw [Nat.add_zero];exact hb
  · rw [Nat.add_zero];exact he
  · rw [Nat.add_zero];exact h
theorem radixPositive {m n:Nat} (x:Fin (m*n)) : 0<n :=
  Nat.pos_of_ne_zero (fun h=>Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq x.isLt ((congrArg (Nat.mul m) h).trans rfl)))
theorem quotBound {m n:Nat} (x:Fin (m*n)) : x.val/n<m := by
  apply Nat.lt_of_not_ge
  intro h
  have z : n*(x.val/n)+x.val%n=x.val := splitNat (radixPositive x) x.val
  have le : n*m≤x.val := (Nat.le_trans (Nat.mul_le_mul_left n h) ((Nat.le_add_right _ _).trans (Nat.le_of_eq z)))
  have le' : m*n≤x.val := Nat.le_trans (Nat.le_of_eq (Nat.mul_comm m n)) le
  exact Nat.not_lt_of_ge le' x.isLt
def rowJoin {m n:Nat} (p:Fin m × Fin n) : Fin (m*n) :=
 ⟨n*p.1.val+p.2.val,productBound p.1.isLt p.2.isLt⟩
def rowSplit {m n:Nat} (x:Fin (m*n)) : Fin m × Fin n :=
  (⟨x.val/n,quotBound x⟩,⟨x.val%n,Nat.mod_lt _ (radixPositive x)⟩)
theorem rowLeft {m n:Nat} (p:Fin m × Fin n) : rowSplit (rowJoin p)=p := by
  have he : n*(rowSplit (rowJoin p)).1.val+(rowSplit (rowJoin p)).2.val=n*p.1.val+p.2.val := splitNat (radixPositive (rowJoin p)) (rowJoin p).val
  have e := productUnique ((rowSplit (rowJoin p)).2.isLt) p.2.isLt he
  exact Prod.ext (Fin.eq_of_val_eq e.1) (Fin.eq_of_val_eq e.2)
theorem rowRight {m n:Nat} (x:Fin (m*n)) : rowJoin (rowSplit x)=x :=
  Fin.eq_of_val_eq (splitNat (radixPositive x) x.val)
def rowEquiv (m n:Nat) : Fin m × Fin n ≃ Fin (m*n) := ⟨rowJoin,rowSplit,rowLeft,rowRight⟩
universe u v
theorem finiteProd {A:Type u} {B:Type v} (ha:Finite A) (hb:Finite B) : Finite (A×B) := by
  cases ha with
  | @intro m e =>
    cases hb with
    | @intro n f =>
      refine @Finite.intro _ (m*n) ?_
      exact ⟨fun p=>rowJoin (e.toFun p.1,f.toFun p.2),
        fun x=>(e.invFun (rowSplit x).1,f.invFun (rowSplit x).2),
        fun p=> (congrArg (fun y : Fin m × Fin n => (e.invFun y.1,f.invFun y.2)) (rowLeft (e.toFun p.1,f.toFun p.2))).trans (Prod.ext (e.left_inv p.1) (f.left_inv p.2)),
        fun x=>by
          have he : (e.toFun (e.invFun (rowSplit x).1),f.toFun (f.invFun (rowSplit x).2))=rowSplit x :=
            Prod.ext (e.right_inv _) (f.right_inv _)
          exact (congrArg rowJoin he).trans (rowRight x)⟩
theorem setFiniteProd {A:Type u} {B:Type v} {s:Set A} {t:Set B} (hs:s.Finite) (ht:t.Finite) : (s ×ˢ t).Finite := by
  have p:Finite (s × t):=finiteProd hs ht
  cases p with
  | @intro n e =>
    let toPair : (s ×ˢ t : Set (A×B)) → s × t := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
    let fromPair : s × t → (s ×ˢ t : Set (A×B)) := fun x => ⟨(x.1.val,x.2.val),⟨x.1.property,x.2.property⟩⟩
    have h1 : ∀ x,fromPair (toPair x)=x := by intro x;cases x;rfl
    have h2 : ∀ x,toPair (fromPair x)=x := by intro x;cases x;rfl
    refine @Finite.intro _ n ?_
    exact ⟨fun x=>e.toFun (toPair x),fun x=>fromPair (e.invFun x),
      fun x=>(congrArg fromPair (e.left_inv (toPair x))).trans (h1 x),
      fun x=>(congrArg e.toFun (h2 (e.invFun x))).trans (e.right_inv x)⟩
theorem instProd {A:Type u} {B:Type v} [ha:Finite A] [hb:Finite B] : Finite (A×B) :=
  finiteProd ha hb
theorem instSetProd {A:Type u} {B:Type v} (s:Set A) (t:Set B) [hs:Finite s] [ht:Finite t] : Finite (s ×ˢ t : Set (A×B)) :=
  setFiniteProd hs ht
private theorem pprodEq {A:Sort u} {B:Sort v} {p q:PProd A B} (a:p.fst=q.fst) (b:p.snd=q.snd) : p=q := by
  cases p;cases q;cases a;cases b;rfl
theorem instPProd {A:Sort u} {B:Sort v} [ha:Finite A] [hb:Finite B] : Finite (PProd A B) := by
  cases ha with
  | @intro m e =>
    cases hb with
    | @intro n f =>
      refine @Finite.intro _ (m*n) ?_
      exact ⟨fun p=>rowJoin (e.toFun p.fst,f.toFun p.snd),
        fun x=>PProd.mk (e.invFun (rowSplit x).1) (f.invFun (rowSplit x).2),
        fun p=> (congrArg (fun y : Fin m × Fin n => PProd.mk (e.invFun y.1) (f.invFun y.2)) (rowLeft (e.toFun p.fst,f.toFun p.snd))).trans (pprodEq (e.left_inv p.fst) (f.left_inv p.snd)),
        fun x=>by
          have he : (e.toFun (e.invFun (rowSplit x).1),f.toFun (f.invFun (rowSplit x).2))=rowSplit x :=
            Prod.ext (e.right_inv _) (f.right_inv _)
          exact (congrArg rowJoin he).trans (rowRight x)⟩
end Peanlib.CloudFiniteProduct
#print axioms Peanlib.CloudFiniteProduct.productBound
#print axioms Peanlib.CloudFiniteProduct.productUnique
#print axioms Peanlib.CloudFiniteProduct.rowEquiv
#print axioms Peanlib.CloudFiniteProduct.finiteProd
#print axioms Peanlib.CloudFiniteProduct.setFiniteProd

#print axioms Peanlib.CloudFiniteProduct.instProd
#print axioms Peanlib.CloudFiniteProduct.instSetProd
#print axioms Peanlib.CloudFiniteProduct.instPProd
