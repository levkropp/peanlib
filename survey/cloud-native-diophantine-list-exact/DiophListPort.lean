import Replay
import Mathlib.NumberTheory.Dioph
namespace Peanlib.ScopeListSum
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e


end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
def cleanHasNotBitCF (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n)≠1
-- The generated sparse cases use exactly this primitive recursor with a proof
-- of the impossible constructor tag. The only proof field is irrelevant.
def sparseNilCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (nil:motive []) (other:cleanHasNotBitCF 1 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=> (cleanHasNotBitCF 1 t.ctorIdx→motive t)→motive t)
    (fun _=>nil) (fun _a _l _ e=>e (show cleanHasNotBitCF 1 1 from by unfold cleanHasNotBitCF;decide)) t other

def sparseConsCF {α:Type u} {motive:List α→Sort v} (t:List α)
    (cons:∀ a l,motive (a::l)) (other:cleanHasNotBitCF 2 t.ctorIdx→motive t) : motive t :=
  @List.rec α (fun t=>(cleanHasNotBitCF 2 t.ctorIdx→motive t)→motive t)
    (fun e=>e (show cleanHasNotBitCF 2 0 from by unfold cleanHasNotBitCF;decide)) (fun a l _ _=>cons a l) t other

def basicForallSparseCF {α:Type u} (p:α→Prop) (l:List α) : Prop :=
  List.brecOn (motive:=fun _=>Prop) l (fun x f=>
    List.casesOn (motive:=fun t=>List.below (motive:=fun _=>Prop) t→Prop) x (fun _=>True)
      (fun a t=>sparseNilCF (motive:=fun t=>List.below (motive:=fun _=>Prop) (a::t)→Prop) t
        (fun _=>p a) (fun _ f=>p a ∧ f.1)) f)

end Peanlib.ScopeListSum

namespace Peanlib.CloudDiophPolynomial
universe u v
set_option maxHeartbeats 0

-- Evaluate a polynomial on pointwise equal tuples by induction on the
-- *IsPoly* syntax witness, not function extensionality on arbitrary maps.
private theorem evalCongr {α:Type u} {p:(α→Nat)→Int} (hp:IsPoly p)
    (x y:α→Nat) (h:∀ i,x i=y i) : p x=p y := by
  induction hp with
  | proj i => exact congrArg Int.ofNat (h i)
  | const k => rfl
  | sub hf hg ihf ihg => exact congrArg₂ Int.sub ihf ihg
  | mul hf hg ihf ihg => exact congrArg₂ Int.mul ihf ihg

private theorem remapPolyProp {α:Type u} {β:Type v} {p:(α→Nat)→Int}
    (hp:IsPoly p) (f:α→β) : IsPoly (fun w:β→Nat=>p (fun i=>w (f i))) := by
  induction hp with
  | proj i => exact IsPoly.proj (f i)
  | const k => exact IsPoly.const k
  | sub hf hg ihf ihg=>exact IsPoly.sub ihf ihg
  | mul hf hg ihf ihg=>exact IsPoly.mul ihf ihg
private def remap {α:Type u} {β:Type v} (f:α→β) (p:Poly α) : Poly β :=
  ⟨fun v=>p.1 (fun i=>v (f i)),remapPolyProp p.2 f⟩
private def pconst {α:Type u} (k:Int) : Poly α := ⟨fun _=>k,IsPoly.const k⟩
private def pproj {α:Type u} (i:α) : Poly α := ⟨fun v=>Int.ofNat (v i),IsPoly.proj i⟩
private def psub {α:Type u} (p q:Poly α) : Poly α :=
  ⟨fun v=>Int.sub (p.1 v) (q.1 v),IsPoly.sub p.2 q.2⟩
private def pmul {α:Type u} (p q:Poly α) : Poly α :=
  ⟨fun v=>Int.mul (p.1 v) (q.1 v),IsPoly.mul p.2 q.2⟩
private def psq {α:Type u} (p:Poly α) : Poly α := pmul p p
private def psqAdd {α:Type u} (p q:Poly α) : Poly α :=
  psub (psq p) (psub (pconst 0) (psq q))

-- Ordinary PA root: exact equality of natural squares. Both implications are
-- recovered constructively since Nat equality is decidable.
private theorem squareNatEq (a b:Nat) : a=b↔a*a=b*b := by
  constructor
  · intro h;exact congrArg (fun n:Nat=>n*n) h
  · intro hs
    cases (inferInstance:Decidable (a=b)) with
    | isTrue he => exact he
    | isFalse hn =>
      exact False.elim (Replay.exportedNegative a b (fun _ back=>hn (back hs)))
private theorem sqMagnitude (a:Int) : Int.mul a a=Int.ofNat (a.natAbs*a.natAbs) := by
  cases a <;> rfl
private theorem absEqSq (a b:Int) : a.natAbs=b.natAbs↔Int.mul a a=Int.mul b b := by
  rw [sqMagnitude a,sqMagnitude b]
  exact (squareNatEq a.natAbs b.natAbs).trans ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
private theorem squareZero (a:Int) : Int.mul a a=0 ↔ a=0 := by
  constructor
  · intro e
    have h : a.natAbs=(0:Int).natAbs := (absEqSq a 0).mpr e
    cases a with
    | ofNat n=>exact congrArg Int.ofNat h
    | negSucc n=>exact False.elim (Nat.noConfusion h)
  · intro e;exact e.symm ▸ rfl
private theorem paddNat (a b:Nat) :
    Int.sub (Int.ofNat a) (Int.sub 0 (Int.ofNat b))=Int.ofNat (a+b) := by
  cases b <;> rfl
private theorem squareSumZero (a b:Int) :
    Int.sub (Int.mul a a) (Int.sub 0 (Int.mul b b))=0 ↔ a=0∧b=0 := by
  rw [sqMagnitude a,sqMagnitude b]
  -- Both squares are nonnegative, so their sum can vanish only at two zeros.
  rw [paddNat]
  constructor
  · intro h
    have hn : a.natAbs*a.natAbs+b.natAbs*b.natAbs=0 := Int.ofNat.inj h
    have h1 : a.natAbs*a.natAbs=0 := Nat.eq_zero_of_add_eq_zero_right hn
    have h2 : b.natAbs*b.natAbs=0 := Nat.eq_zero_of_add_eq_zero_left hn
    exact ⟨(squareZero a).mp ((sqMagnitude a).trans (congrArg Int.ofNat h1)),
      (squareZero b).mp ((sqMagnitude b).trans (congrArg Int.ofNat h2))⟩
  · intro ⟨e1,e2⟩;cases e1;cases e2;rfl
private theorem squareProductZero (a b:Int) :
    Int.mul (Int.mul a a) (Int.mul b b)=0 ↔ a=0∨b=0 := by
  rw [sqMagnitude a,sqMagnitude b]
  constructor
  · intro h
    have hn : (a.natAbs*a.natAbs)*(b.natAbs*b.natAbs)=0 := Int.ofNat.inj h
    cases Nat.mul_eq_zero.mp hn with
    | inl ha => exact .inl ((squareZero a).mp ((sqMagnitude a).trans (congrArg Int.ofNat ha)))
    | inr hb => exact .inr ((squareZero b).mp ((sqMagnitude b).trans (congrArg Int.ofNat hb)))
  · intro h
    cases h with
    | inl e=>cases e;change Int.ofNat (0*(b.natAbs*b.natAbs))=Int.ofNat 0;rw [Nat.zero_mul]
    | inr e=>cases e;change Int.ofNat ((a.natAbs*a.natAbs)*0)=Int.ofNat 0;rw [Nat.mul_zero]
private theorem subNatZero (a b:Nat) : Int.subNatNat a b=0↔a=b := by
  unfold Int.subNatNat
  cases e:b-a with
  | zero =>
    change Int.ofNat (a-b)=Int.ofNat 0 ↔ a=b
    constructor
    · intro h
      exact Nat.le_antisymm (Nat.le_of_sub_eq_zero (Int.ofNat.inj h)) (Nat.le_of_sub_eq_zero e)
    · intro h
      cases h
      rw [Nat.sub_self]
  | succ k =>
    constructor
    · intro h;cases h
    · intro h
      cases h
      rw [Nat.sub_self] at e
      cases e
private theorem subZero (a b:Int) : Int.sub a b=0↔a=b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.ofNat m=Int.ofNat 0↔Int.ofNat m=Int.ofNat 0
        exact Iff.rfl
      | succ n =>
        change Int.subNatNat m n.succ=0 ↔ Int.ofNat m=Int.ofNat n.succ
        exact (subNatZero m n.succ).trans ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
    | negSucc n =>
      change Int.ofNat (m+n.succ)=Int.ofNat 0↔Int.ofNat m=Int.negSucc n
      constructor
      · intro h
        have e:=Int.ofNat.inj h
        rw [Nat.add_succ] at e
        cases e
      · intro h;cases h
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.negSucc m=Int.ofNat 0↔Int.negSucc m=Int.ofNat 0
        exact Iff.rfl
      | succ n =>
        change Int.negSucc (m+n+1)=Int.ofNat 0↔Int.negSucc m=Int.ofNat n.succ
        constructor
        · intro h;cases h
        · intro h;cases h
    | negSucc n =>
      change Int.subNatNat n.succ m.succ=0↔Int.negSucc m=Int.negSucc n
      constructor
      · intro h
        exact congrArg Int.negSucc (Nat.succ.inj ((subNatZero n.succ m.succ).mp h)).symm
      · intro h
        exact (subNatZero n.succ m.succ).mpr (congrArg Nat.succ (Int.negSucc.inj h).symm)

-- Direct no-dummies construction. The lifted polynomial ignores the right
-- tuple by definition. The function is never identified via Funext.
private theorem noDummy {α:Type u} {S:Set (α→Nat)} (p:Poly α)
    (h:∀ w,S w↔p.1 w=0) : Dioph S := by
  refine ⟨PEmpty,remap Sum.inl p,?_⟩
  intro w;constructor
  · intro hw;exact ⟨PEmpty.elim,(h w).mp hw⟩
  · intro ⟨_,hw⟩;exact (h w).mpr hw

theorem absPoly {α:Type u} (p:Poly α) : Dioph.DiophFn fun v=>(p.1 v).natAbs := by
  change Dioph {v:Option α→Nat| (p.1 (v ∘ some)).natAbs=v none}
  let a := remap some p
  let b : Poly (Option α) := pproj none
  refine noDummy (psub (psq a) (psq b)) ?_
  intro v
  change (p.1 (v ∘ some)).natAbs=v none ↔
    Int.sub (Int.mul (p.1 (v ∘ some)) (p.1 (v ∘ some))) (Int.mul (Int.ofNat (v none)) (Int.ofNat (v none)))=0
  exact (absEqSq (p.1 (v ∘ some)) (Int.ofNat (v none))).trans (subZero _ _).symm
theorem projection {α:Type u} (i:α) : Dioph.DiophFn fun v:α→Nat=>v i :=
  absPoly (pproj i)
theorem constant {α:Type} (n:Nat) : Dioph.DiophFn (Function.const (α→Nat) n) :=
  absPoly (pconst (Int.ofNat n))

private theorem combine {α:Type u} {S T:Set (α→Nat)} (d:Dioph S) (d':Dioph T)
    (useAnd:Bool) : Dioph {v| if useAnd then S v∧T v else S v∨T v} := by
  obtain ⟨β,p,hp⟩:=d
  obtain ⟨γ,q,hq⟩:=d'
  let embedL : α⊕β→α⊕(β⊕γ) := Sum.elim Sum.inl (fun x=>Sum.inr (Sum.inl x))
  let embedR : α⊕γ→α⊕(β⊕γ) := Sum.elim Sum.inl (fun x=>Sum.inr (Sum.inr x))
  let pl := remap embedL p
  let qr := remap embedR q
  have evalL (v:α→Nat) (w:β⊕γ→Nat) :
      pl.1 (Sum.elim v w)=p.1 (Sum.elim v (fun i=>w (Sum.inl i))) := by
    apply evalCongr p.2
    intro i;cases i <;> rfl
  have evalR (v:α→Nat) (w:β⊕γ→Nat) :
      qr.1 (Sum.elim v w)=q.1 (Sum.elim v (fun i=>w (Sum.inr i))) := by
    apply evalCongr q.2
    intro i;cases i <;> rfl
  cases useAnd with
  | true =>
    refine ⟨β⊕γ,psqAdd pl qr,?_⟩
    intro v
    constructor
    · intro hh
      obtain ⟨w,hw⟩:=(hp v).mp hh.1
      obtain ⟨z,hz⟩:=(hq v).mp hh.2
      refine ⟨Sum.elim w z,?_⟩
      change Int.sub (Int.mul (pl.1 _) (pl.1 _)) (Int.sub 0 (Int.mul (qr.1 _) (qr.1 _)))=0
      apply (squareSumZero _ _).mpr
      exact ⟨(evalL v (Sum.elim w z)).trans hw,(evalR v (Sum.elim w z)).trans hz⟩
    · intro ⟨w,hw⟩
      change Int.sub (Int.mul (pl.1 _) (pl.1 _)) (Int.sub 0 (Int.mul (qr.1 _) (qr.1 _)))=0 at hw
      have ⟨hl,hr⟩:=(squareSumZero _ _).mp hw
      exact ⟨(hp v).mpr ⟨fun i=>w (Sum.inl i),(evalL v w).symm.trans hl⟩,
        (hq v).mpr ⟨fun i=>w (Sum.inr i),(evalR v w).symm.trans hr⟩⟩
  | false =>
    refine ⟨β⊕γ,pmul (psq pl) (psq qr),?_⟩
    intro v
    constructor
    · intro hh
      cases hh with
      | inl hh =>
        obtain ⟨w,hw⟩:=(hp v).mp hh
        let z:γ→Nat:=fun _=>0
        refine ⟨Sum.elim w z,?_⟩
        change Int.mul (Int.mul (pl.1 _) (pl.1 _)) (Int.mul (qr.1 _) (qr.1 _))=0
        exact (squareProductZero _ _).mpr (.inl ((evalL v (Sum.elim w z)).trans hw))
      | inr hh =>
        obtain ⟨z,hz⟩:=(hq v).mp hh
        let w:β→Nat:=fun _=>0
        refine ⟨Sum.elim w z,?_⟩
        change Int.mul (Int.mul (pl.1 _) (pl.1 _)) (Int.mul (qr.1 _) (qr.1 _))=0
        exact (squareProductZero _ _).mpr (.inr ((evalR v (Sum.elim w z)).trans hz))
    · intro ⟨w,hw⟩
      change Int.mul (Int.mul (pl.1 _) (pl.1 _)) (Int.mul (qr.1 _) (qr.1 _))=0 at hw
      cases (squareProductZero _ _).mp hw with
      | inl hl=>exact .inl ((hp v).mpr ⟨fun i=>w (Sum.inl i),(evalL v w).symm.trans hl⟩)
      | inr hr=>exact .inr ((hq v).mpr ⟨fun i=>w (Sum.inr i),(evalR v w).symm.trans hr⟩)

theorem intersection {α:Type u} {S T:Set (α→Nat)} (d:Dioph S) (dt:Dioph T) : Dioph (S∩T) :=
  combine d dt true
theorem union {α:Type u} {S T:Set (α→Nat)} (d:Dioph S) (dt:Dioph T) : Dioph (S∪T) :=
  combine d dt false
private theorem dioCongr {α:Type u} {S T:Set (α→Nat)} (d:Dioph S) (h:∀ v,S v↔T v) : Dioph T := by
  obtain ⟨β,p,hp⟩:=d
  exact ⟨β,p,fun v=>(h v).symm.trans (hp v)⟩
private def allCF {α:Type u} (p:α→Prop) (xs:List α) : Prop :=
  Peanlib.ScopeListSum.basicForallSparseCF p xs
theorem listForall {α:Type u} (l:List (Set (α→Nat))) (d:allCF Dioph l) :
    Dioph {v|allCF (fun S:Set (α→Nat)=>S v) l} := by
  induction l with
  | nil =>
    refine noDummy (pconst 0) ?_
    intro v
    exact ⟨fun _=>rfl,fun _=>True.intro⟩
  | cons S l ih =>
    cases l with
    | nil => exact d
    | cons T l =>
      exact intersection d.1 (ih d.2)
#print axioms absPoly
#print axioms projection
#print axioms constant
#print axioms intersection
#print axioms union
#print axioms listForall
end Peanlib.CloudDiophPolynomial

namespace Peanlib.CloudDiophPolynomial
universe u
-- Structural polynomial evaluation rather than function equality is used
-- when reindexing variables or combining existential witnesses.
private theorem reindex {α β:Type u} {S:Set (α→Nat)} (g:α→β) (d:Dioph S) :
    Dioph {v:β→Nat| S (v ∘ g)} := by
  obtain ⟨γ,p,hp⟩:=d
  let emb:α⊕γ→β⊕γ := Sum.elim (Sum.inl ∘ g) Sum.inr
  let q:=remap emb p
  refine ⟨γ,q,?_⟩
  intro v
  have eqv (t:γ→Nat) : q.1 (Sum.elim v t)=p.1 (Sum.elim (v ∘ g) t) := by
    apply evalCongr p.2
    intro i;cases i <;> rfl
  constructor
  · intro hv;obtain ⟨t,ht⟩:=(hp (v ∘ g)).mp hv
    exact ⟨t,(eqv t).trans ht⟩
  · intro ⟨t,ht⟩;exact (hp (v ∘ g)).mpr ⟨t,(eqv t).symm.trans ht⟩
private theorem existsD {α β:Type u} {S:Set ((α⊕β)→Nat)} (d:Dioph S) :
    Dioph {v:α→Nat| ∃ w:β→Nat, S (Sum.elim v w)} := by
  obtain ⟨γ,p,hp⟩:=d
  let emb:(α⊕β)⊕γ→α⊕(β⊕γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b=>Sum.inr (Sum.inl b))) (fun c=>Sum.inr (Sum.inr c))
  let q:=remap emb p
  refine ⟨β⊕γ,q,?_⟩
  intro v
  have eqv (t:β⊕γ→Nat) : q.1 (Sum.elim v t)=p.1 (Sum.elim (Sum.elim v (t ∘ Sum.inl)) (t ∘ Sum.inr)) := by
    apply evalCongr p.2
    intro i;cases i with
    | inl i=>cases i <;> rfl
    | inr i=>rfl
  constructor
  · intro ⟨w,hw⟩
    obtain ⟨t,ht⟩:=(hp (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w t,(eqv (Sum.elim w t)).trans ht⟩
  · intro ⟨t,ht⟩
    exact ⟨t ∘ Sum.inl,(hp _).mpr ⟨t ∘ Sum.inr,(eqv t).symm.trans ht⟩⟩
private theorem existsSmall {α:Type u} {β:Type} {S:Set ((α⊕β)→Nat)} (d:Dioph S) :
    Dioph {v:α→Nat| ∃ w:β→Nat, S (Sum.elim v w)} := by
  obtain ⟨γ,p,hp⟩:=d
  let emb:(α⊕β)⊕γ→α⊕(β⊕γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b=>Sum.inr (Sum.inl b))) (fun c=>Sum.inr (Sum.inr c))
  let q:=remap emb p
  refine ⟨β⊕γ,q,?_⟩
  intro v
  have eqv (t:β⊕γ→Nat) : q.1 (Sum.elim v t)=p.1 (Sum.elim (Sum.elim v (t ∘ Sum.inl)) (t ∘ Sum.inr)) := by
    apply evalCongr p.2
    intro i;cases i with
    | inl i=>cases i <;> rfl
    | inr i=>rfl
  constructor
  · intro ⟨w,hw⟩
    obtain ⟨t,ht⟩:=(hp (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w t,(eqv (Sum.elim w t)).trans ht⟩
  · intro ⟨t,ht⟩
    exact ⟨t ∘ Sum.inl,(hp _).mpr ⟨t ∘ Sum.inr,(eqv t).symm.trans ht⟩⟩
private theorem reindexFn {α β:Type u} {f:(α→Nat)→Nat} (g:α→β)
    (h:Dioph.DiophFn f) : Dioph.DiophFn fun v=>f (v ∘ g) :=
  reindex (Option.map g) h

private theorem binaryCompose {α:Type u} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g)
    (R:(α→Nat)→Nat→Nat→Prop)
    (d:Dioph {w:α⊕Bool→Nat| R (w ∘ Sum.inl) (w (Sum.inr false)) (w (Sum.inr true))}) :
    Dioph {v:α→Nat|R v (f v) (g v)} := by
  let em (b:Bool) : Option α→α⊕Bool := fun i=>match i with
    | none=>Sum.inr b
    | some i=>Sum.inl i
  let S1 : Set (α⊕Bool→Nat) := fun w=> f (w ∘ Sum.inl)=w (Sum.inr false)
  let S2 : Set (α⊕Bool→Nat) := fun w=> g (w ∘ Sum.inl)=w (Sum.inr true)
  let S3 : Set (α⊕Bool→Nat) := fun w=> R (w ∘ Sum.inl) (w (Sum.inr false)) (w (Sum.inr true))
  have d1 : Dioph S1 := reindex (em false) df
  have d2 : Dioph S2 := reindex (em true) dg
  have dd : Dioph ((S1∩S2)∩S3) := @intersection (α⊕Bool) (S1∩S2) S3 (@intersection (α⊕Bool) S1 S2 d1 d2) d
  have d3 := @existsSmall α Bool ((S1∩S2)∩S3) dd
  apply dioCongr d3
  intro v
  constructor
  · intro ⟨w,⟨⟨hf,hg⟩,hr⟩⟩
    change f v=w false at hf
    change g v=w true at hg
    change R v (w false) (w true) at hr
    change R v (f v) (g v)
    rw [hf,hg]
    exact hr
  · intro h
    let w:Bool→Nat:=fun b=>match b with | false=>f v | true=>g v
    exact ⟨w,⟨⟨rfl,rfl⟩,h⟩⟩

private theorem binaryGraph {α:Type u} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) (op:Nat→Nat→Nat)
    (d:Dioph {w:Option α⊕Bool→Nat| op (w (Sum.inr false)) (w (Sum.inr true))=w (Sum.inl none)}) :
    Dioph.DiophFn fun v=>op (f v) (g v) :=
  binaryCompose (reindexFn some df) (reindexFn some dg) (fun v x y=>op x y=v none) d

private def padd {α:Type u} (p q:Poly α) : Poly α := psub p (psub (pconst 0) q)
theorem addDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph.DiophFn fun v=>f v+g v := by
  apply binaryGraph df dg (·+·)
  apply noDummy (psub (padd (pproj (Sum.inr false)) (pproj (Sum.inr true))) (pproj (Sum.inl none)))
  intro w
  change w (Sum.inr false)+w (Sum.inr true)=w (Sum.inl none) ↔
    Int.sub (Int.sub (Int.ofNat (w (Sum.inr false))) (Int.sub 0 (Int.ofNat (w (Sum.inr true))))) (Int.ofNat (w (Sum.inl none)))=0
  rw [paddNat]
  exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
theorem mulDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph.DiophFn fun v=>f v*g v := by
  apply binaryGraph df dg (·*·)
  apply noDummy (psub (pmul (pproj (Sum.inr false)) (pproj (Sum.inr true))) (pproj (Sum.inl none)))
  intro w
  change w (Sum.inr false)*w (Sum.inr true)=w (Sum.inl none) ↔
    Int.sub (Int.ofNat (w (Sum.inr false)*w (Sum.inr true))) (Int.ofNat (w (Sum.inl none)))=0
  exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
theorem eqDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph {v|f v=g v} := by
  apply binaryCompose df dg (fun _ x y=>x=y)
  apply noDummy (psub (pproj (Sum.inr false)) (pproj (Sum.inr true)))
  intro w
  change w (Sum.inr false)=w (Sum.inr true) ↔
    Int.sub (Int.ofNat (w (Sum.inr false))) (Int.ofNat (w (Sum.inr true)))=0
  exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
#print axioms addDioph
#print axioms mulDioph
#print axioms eqDioph
end Peanlib.CloudDiophPolynomial

namespace Peanlib.CloudDiophPolynomial
universe u
private theorem leConstraint {α:Type u} (x y:α) : Dioph {w:α→Nat|w x≤w y} := by
  let p : Poly (α ⊕ PUnit) :=
    psub (padd (pproj (Sum.inl x)) (pproj (Sum.inr PUnit.unit))) (pproj (Sum.inl y))
  have d : Dioph {w:(α⊕PUnit)→Nat|w (Sum.inl x)+w (Sum.inr PUnit.unit)=w (Sum.inl y)} := by
    refine noDummy p ?_
    intro w
    change w (Sum.inl x)+w (Sum.inr PUnit.unit)=w (Sum.inl y) ↔
      Int.sub (Int.sub (Int.ofNat (w (Sum.inl x))) (Int.sub 0 (Int.ofNat (w (Sum.inr PUnit.unit))))) (Int.ofNat (w (Sum.inl y)))=0
    rw [paddNat]
    exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
  apply dioCongr (existsD d)
  intro v
  constructor
  · intro ⟨w,h⟩;exact Nat.le.intro h
  · intro h;obtain ⟨k,hk⟩:=Nat.le.dest h
    exact ⟨fun _=>k,hk⟩
private theorem ltConstraint {α:Type u} (x y:α) : Dioph {w:α→Nat|w x<w y} := by
  let p : Poly (α⊕PUnit) :=
    psub (padd (padd (pproj (Sum.inl x)) (pconst 1)) (pproj (Sum.inr PUnit.unit))) (pproj (Sum.inl y))
  have d : Dioph {w:(α⊕PUnit)→Nat|w (Sum.inl x)+1+w (Sum.inr PUnit.unit)=w (Sum.inl y)} := by
    refine noDummy p ?_
    intro w
    change w (Sum.inl x)+1+w (Sum.inr PUnit.unit)=w (Sum.inl y) ↔
      Int.sub (Int.sub (Int.sub (Int.ofNat (w (Sum.inl x))) (Int.sub 0 1)) (Int.sub 0 (Int.ofNat (w (Sum.inr PUnit.unit))))) (Int.ofNat (w (Sum.inl y)))=0
    rw [show (1:Int)=Int.ofNat 1 from rfl,paddNat,paddNat]
    exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
  apply dioCongr (existsD d)
  intro v
  constructor
  · intro ⟨w,h⟩;exact Nat.le.intro h
  · intro h;obtain ⟨k,hk⟩:=Nat.le.dest h
    exact ⟨fun _=>k,hk⟩
private theorem dvdConstraint {α:Type u} (x y:α) : Dioph {w:α→Nat|w x∣w y} := by
  let p : Poly (α⊕PUnit) :=
    psub (pmul (pproj (Sum.inl x)) (pproj (Sum.inr PUnit.unit))) (pproj (Sum.inl y))
  have d : Dioph {w:(α⊕PUnit)→Nat|w (Sum.inl x)*w (Sum.inr PUnit.unit)=w (Sum.inl y)} := by
    refine noDummy p ?_
    intro w
    change w (Sum.inl x)*w (Sum.inr PUnit.unit)=w (Sum.inl y) ↔
      Int.sub (Int.ofNat (w (Sum.inl x)*w (Sum.inr PUnit.unit))) (Int.ofNat (w (Sum.inl y)))=0
    exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
  apply dioCongr (existsD d)
  intro v
  exact ⟨fun ⟨w,hw⟩=>⟨w PUnit.unit,hw.symm⟩,fun ⟨k,hk⟩=>⟨fun _=>k,hk.symm⟩⟩
theorem leDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph {v|f v≤g v} :=
  binaryCompose df dg (fun _ x y=>x≤y) (leConstraint (Sum.inr false) (Sum.inr true))
theorem ltDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph {v|f v<g v} :=
  binaryCompose df dg (fun _ x y=>x<y) (ltConstraint (Sum.inr false) (Sum.inr true))
theorem dvdDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph {v|f v∣g v} :=
  binaryCompose df dg (fun _ x y=>x∣y) (dvdConstraint (Sum.inr false) (Sum.inr true))
theorem neDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph {v|f v≠g v} := by
  apply dioCongr (union (ltDioph df dg) (ltDioph dg df))
  intro v
  constructor
  · intro h;cases h with
    | inl h=>exact Nat.ne_of_lt h
    | inr h=>exact (Nat.ne_of_lt h).symm
  · intro h
    cases Nat.lt_trichotomy (f v) (g v) with
    | inl h=>exact .inl h
    | inr h2=>cases h2 with
      | inl e=>exact False.elim (h e)
      | inr h=>exact .inr h
#print axioms leDioph
#print axioms ltDioph
#print axioms dvdDioph
#print axioms neDioph
end Peanlib.CloudDiophPolynomial

namespace Peanlib.CloudDiophPolynomial
private theorem natAddSubCF (a b:Nat) : a+b-b=a := by
  induction b with
  | zero=>rfl
  | succ b ih =>
    rw [Nat.add_succ,Nat.succ_sub_succ_eq_sub]
    exact ih
private theorem natSubAddCF {a b:Nat} (h:b≤a) : a-b+b=a := by
  induction b generalizing a with
  | zero=>rw [Nat.sub_zero,Nat.add_zero]
  | succ b ih =>
    cases a with
    | zero=>exact False.elim (Nat.not_succ_le_zero b h)
    | succ a =>
      have h' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,ih h']
private theorem natSubZeroCF {a b:Nat} (h:a≤b) : a-b=0 := by
  induction b generalizing a with
  | zero => cases a with
    | zero=>rfl
    | succ a=>exact False.elim (Nat.not_succ_le_zero a h)
  | succ b ih =>
    cases a with
    | zero=>exact Nat.zero_sub _
    | succ a=>rw [Nat.succ_sub_succ_eq_sub,ih (Nat.le_of_succ_le_succ h)]
theorem subDioph {α:Type} {f g:(α→Nat)→Nat} (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph.DiophFn fun v=>f v-g v := by
  apply binaryGraph df dg (·-·)
  let S1 : Set (Option α⊕Bool→Nat) := fun w=> w (Sum.inr false)=w (Sum.inl none)+w (Sum.inr true)
  let S2 : Set (Option α⊕Bool→Nat) := fun w=> w (Sum.inr false)≤w (Sum.inr true)
  let S3 : Set (Option α⊕Bool→Nat) := fun w=> w (Sum.inl none)=0
  have d1 : Dioph S1 := by
    refine noDummy (psub (pproj (Sum.inr false)) (padd (pproj (Sum.inl none)) (pproj (Sum.inr true)))) ?_
    intro w
    change w (Sum.inr false)=w (Sum.inl none)+w (Sum.inr true) ↔
      Int.sub (Int.ofNat (w (Sum.inr false))) (Int.sub (Int.ofNat (w (Sum.inl none))) (Int.sub 0 (Int.ofNat (w (Sum.inr true)))))=0
    rw [paddNat]
    exact ⟨fun h=>(subZero _ _).mpr (congrArg Int.ofNat h),fun h=>Int.ofNat.inj ((subZero _ _).mp h)⟩
  have d2 : Dioph S2 := leConstraint (Sum.inr false) (Sum.inr true)
  have d3 : Dioph S3 := by
    refine noDummy (pproj (Sum.inl none)) ?_
    intro w
    exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  apply dioCongr (@union (Option α⊕Bool) S1 (S2∩S3) d1 (@intersection (Option α⊕Bool) S2 S3 d2 d3))
  intro w
  let x:=w (Sum.inr false)
  let y:=w (Sum.inr true)
  let z:=w (Sum.inl none)
  change (x=z+y ∨ x≤y ∧ z=0)↔x-y=z
  constructor
  · intro h
    cases h with
    | inl h=>rw [h,natAddSubCF]
    | inr h=>exact (natSubZeroCF h.1).trans h.2.symm
  · intro h
    cases Nat.le_total x y with
    | inl le=>exact .inr ⟨le,h.symm.trans (natSubZeroCF le)⟩
    | inr le=>exact .inl ((natSubAddCF le).symm.trans (congrArg (fun n:Nat=>n+y) h))
#print axioms subDioph
end Peanlib.CloudDiophPolynomial
