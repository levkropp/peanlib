import Replay
import Mathlib.NumberTheory.Dioph
import QuotRemReplay
import GraphHost
import PellMatPort
import PellPowPort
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
  @List.brecOn α (fun _=>Prop) xs (fun l f =>
    (List.casesOn (motive:=fun l:List α=>List.below (motive:=fun _=>Prop) l→Prop) l
      (fun _=>True)
      (fun x t=>
        List.casesOn (motive:=fun t:List α=>List.below (motive:=fun _=>Prop) (x::t)→Prop) t
          (fun _=>p x)
          (fun y ys z=>p x ∧ z.1))) f)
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

namespace Peanlib.CloudQuotRemGraph
open Peanlib.Compare
-- Exact PA split uniqueness continuation, preserving both quotients and
-- remainders. The earlier released helper projected only the remainder.
theorem splitUnique (m a b r s:Nat) (hr:r<m) (hs:s<m)
    (e:m*a+r=m*b+s) : a=b ∧ r=s := by
  constructor
  · apply Decidable.byContradiction
    intro deny
    apply QuotRemReplay.exportedNegative
    intro _ hsplit
    apply hsplit m a b r s ((nltIff _ _).mpr hr) ((nltIff _ _).mpr hs)
    intro forward _
    exact forward e (fun hab _=>deny hab)
  · apply Decidable.byContradiction
    intro deny
    apply QuotRemReplay.exportedNegative
    intro _ hsplit
    apply hsplit m a b r s ((nltIff _ _).mpr hr) ((nltIff _ _).mpr hs)
    intro forward _
    exact forward e (fun _ hrs=>deny hrs)
def Graph (x d q r:Nat) : Prop :=
  (d=0 ∧ q=0 ∧ r=x) ∨ ∃ k:Nat,r+1+k=d ∧ d*q+r=x
theorem nativeQuotRem (x d q r:Nat) : Graph x d q r ↔ q=x/d ∧ r=x%d := by
  constructor
  · intro h
    cases h with
    | inl hz =>
      obtain ⟨hd,hq,hr⟩:=hz
      rw [hd,byZero,modZero]
      exact ⟨hq,hr⟩
    | inr hp =>
      obtain ⟨k,hk,he⟩:=hp
      have hr:r<d := Nat.le.intro hk
      have hd:0<d := Nat.lt_of_lt_of_le (Nat.succ_pos r) hr
      exact splitUnique d q (x/d) r (x%d) hr (Nat.mod_lt x hd) (he.trans (splitNat hd x).symm)
  · intro ⟨hq,hr⟩
    rw [hq,hr]
    cases d with
    | zero => exact .inl ⟨rfl,byZero _,modZero _⟩
    | succ d =>
      have hd:0<d.succ := Nat.succ_pos d
      obtain ⟨k,hk⟩:=Nat.le.dest (Nat.mod_lt x hd)
      exact .inr ⟨k,hk,splitNat hd x⟩
#print axioms splitUnique
#print axioms nativeQuotRem
end Peanlib.CloudQuotRemGraph


namespace Peanlib.CloudDiophPolynomial
open Peanlib.CloudQuotRemGraph
private theorem graphD {α:Type} (x d q r:α) :
    Dioph {w:α→Nat | Graph (w x) (w d) (w q) (w r)} := by
  have h0 : Dioph {w:α→Nat | w d=0} := eqDioph (projection d) (constant 0)
  have h1 : Dioph {w:α→Nat | w q=0} := eqDioph (projection q) (constant 0)
  have h2 : Dioph {w:α→Nat | w r=w x} := eqDioph (projection r) (projection x)
  have hz : Dioph {w:α→Nat | w d=0 ∧ w q=0 ∧ w r=w x} :=
    intersection h0 (intersection h1 h2)
  have hp : Dioph {w:α→Nat | w r<w d ∧ w d*w q+w r=w x} :=
    intersection (ltDioph (projection r) (projection d))
      (eqDioph (addDioph (mulDioph (projection d) (projection q)) (projection r)) (projection x))
  apply dioCongr (union hz hp)
  intro w
  constructor
  · intro h
    cases h with
    | inl h => exact .inl h
    | inr h =>
      obtain ⟨k,hk⟩:=Nat.le.dest h.1
      exact .inr ⟨k,hk,h.2⟩
  · intro h
    cases h with
    | inl h => exact .inl h
    | inr h =>
      obtain ⟨k,hk,he⟩:=h
      exact .inr ⟨Nat.le.intro hk,he⟩

theorem quotientDioph {α:Type} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) : Dioph.DiophFn fun v=>f v/g v := by
  apply binaryGraph df dg (·/·)
  let γ := Option α⊕Bool
  let S : Set ((γ⊕PUnit)→Nat) := fun w =>
    Graph (w (Sum.inl (Sum.inr false))) (w (Sum.inl (Sum.inr true)))
      (w (Sum.inl (Sum.inl none))) (w (Sum.inr PUnit.unit))
  have dd : Dioph S := graphD _ _ _ _
  apply dioCongr (existsSmall dd)
  intro w
  change (∃ r:PUnit→Nat, Graph (w (Sum.inr false)) (w (Sum.inr true))
    (w (Sum.inl none)) (r PUnit.unit)) ↔ w (Sum.inr false)/w (Sum.inr true)=w (Sum.inl none)
  constructor
  · intro ⟨r,hr⟩
    exact ((nativeQuotRem _ _ _ _).mp hr).1.symm
  · intro h
    exact ⟨fun _=>w (Sum.inr false)%w (Sum.inr true),(nativeQuotRem _ _ _ _).mpr ⟨h.symm,rfl⟩⟩

theorem remainderDioph {α:Type} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) : Dioph.DiophFn fun v=>f v%g v := by
  apply binaryGraph df dg (·%·)
  let γ := Option α⊕Bool
  let S : Set ((γ⊕PUnit)→Nat) := fun w =>
    Graph (w (Sum.inl (Sum.inr false))) (w (Sum.inl (Sum.inr true)))
      (w (Sum.inr PUnit.unit)) (w (Sum.inl (Sum.inl none)))
  have dd : Dioph S := graphD _ _ _ _
  apply dioCongr (existsSmall dd)
  intro w
  change (∃ q:PUnit→Nat, Graph (w (Sum.inr false)) (w (Sum.inr true))
    (q PUnit.unit) (w (Sum.inl none))) ↔ w (Sum.inr false)%w (Sum.inr true)=w (Sum.inl none)
  constructor
  · intro ⟨q,hq⟩
    exact ((nativeQuotRem _ _ _ _).mp hq).2.symm
  · intro h
    exact ⟨fun _=>w (Sum.inr false)/w (Sum.inr true),(nativeQuotRem _ _ _ _).mpr ⟨rfl,h.symm⟩⟩

theorem modEqDioph {α:Type} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) {h:(α→Nat)→Nat} (dh:Dioph.DiophFn h) :
    Dioph {v|Nat.ModEq (h v) (f v) (g v)} :=
  eqDioph (remainderDioph df dh) (remainderDioph dg dh)
#print axioms quotientDioph
#print axioms remainderDioph
#print axioms modEqDioph
end Peanlib.CloudDiophPolynomial

namespace Peanlib.CloudDiophPolynomial
open PellMatHost.CheckedPellMatiyasevic
private noncomputable def finIdx {n:Nat} (i:Fin2 n) : Nat :=
  Fin2.rec (motive:=fun _ _=>Nat) 0 (fun _ r=>r+1) i
private abbrev Four := Fin2 4
private abbrev Five := Fin2 5
private abbrev Var := Four⊕Five
private def A : Four := Fin2.fz
private def K : Four := Fin2.fs Fin2.fz
private def X : Four := Fin2.fs (Fin2.fs Fin2.fz)
private def Y : Four := Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz))
private def U : Five := Fin2.fz
private def V : Five := Fin2.fs Fin2.fz
private def S : Five := Fin2.fs (Fin2.fs Fin2.fz)
private def T : Five := Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz))
private def B : Five := Fin2.fs (Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz)))
private def witness (a k x y u v s t b:Nat) : Prop :=
  x*x-(a*a-1)*y*y=1 ∧ u*u-(a*a-1)*v*v=1 ∧
  s*s-(b*b-1)*t*t=1 ∧ 1<b ∧ Nat.ModEq (4*y) b 1 ∧
  Nat.ModEq u b a ∧ 0<v ∧ y*y∣v ∧ Nat.ModEq u s x ∧ Nat.ModEq (4*y) t k
private theorem normD {α:Type} {a x y:(α→Nat)→Nat}
    (da:Dioph.DiophFn a) (dx:Dioph.DiophFn x) (dy:Dioph.DiophFn y) :
    Dioph {w|x w*x w-(a w*a w-1)*y w*y w=1} :=
  eqDioph (subDioph (mulDioph dx dx)
    (mulDioph (mulDioph (subDioph (mulDioph da da) (constant 1)) dy) dy)) (constant 1)

private theorem witnessD :
    Dioph {w:Var→Nat|witness (w (Sum.inl A)) (w (Sum.inl K))
      (w (Sum.inl X)) (w (Sum.inl Y)) (w (Sum.inr U)) (w (Sum.inr V))
      (w (Sum.inr S)) (w (Sum.inr T)) (w (Sum.inr B))} := by
  have da := projection (Sum.inl A:Var)
  have dk := projection (Sum.inl K:Var)
  have dx := projection (Sum.inl X:Var)
  have dy := projection (Sum.inl Y:Var)
  have du := projection (Sum.inr U:Var)
  have dv := projection (Sum.inr V:Var)
  have ds := projection (Sum.inr S:Var)
  have dt := projection (Sum.inr T:Var)
  have db := projection (Sum.inr B:Var)
  have dm := mulDioph (constant 4) dy
  exact intersection (normD da dx dy)
    (intersection (normD da du dv)
      (intersection (normD db ds dt)
        (intersection (ltDioph (constant 1) db)
          (intersection (modEqDioph db (constant 1) dm)
            (intersection (modEqDioph db da du)
              (intersection (ltDioph (constant 0) dv)
                (intersection (dvdDioph (mulDioph dy dy) dv)
                  (intersection (modEqDioph ds dx du) (modEqDioph dt dk dm)))))))))

private theorem witnessExistsD :
    Dioph {w:Four→Nat|∃ u v s t b:Nat,witness (w A) (w K) (w X) (w Y) u v s t b} := by
  apply dioCongr (@existsSmall Four Five _ witnessD)
  intro w
  constructor
  · intro ⟨q,hq⟩
    exact ⟨q U,q V,q S,q T,q B,hq⟩
  · intro ⟨u,v,s,t,b,h⟩
    let q:Five→Nat:=fun i=>match finIdx i with
      | 0=>u | 1=>v | 2=>s | 3=>t | _=>b
    exact ⟨q,h⟩

theorem pellDioph :
    Dioph {v:Vector3 Nat 4|MatLHS (v A) (v K) (v X) (v Y)} := by
  have d1 := ltDioph (constant 1) (projection A)
  have d2 := leDioph (projection K) (projection Y)
  have dz := intersection (eqDioph (projection X) (constant 1))
      (eqDioph (projection Y) (constant 0))
  apply dioCongr (intersection d1 (intersection d2 (union dz witnessExistsD)))
  intro w
  change MatRHS (w A) (w K) (w X) (w Y) ↔ MatLHS (w A) (w K) (w X) (w Y)
  exact (PellMatHost.CheckedQuadPort.matiyasevic (a:=w A) (k:=w K) (x:=w X) (y:=w Y)).symm

private noncomputable def emXN (i:Four) : Option (Fin2 2)⊕Unit :=
  match finIdx i with
  | 0=>Sum.inl (some Fin2.fz)
  | 1=>Sum.inl (some (Fin2.fs Fin2.fz))
  | 2=>Sum.inl none
  | _=>Sum.inr Unit.unit

theorem xnDioph :
    Dioph.DiophPFun fun v:Vector3 Nat 2=>⟨1<v Fin2.fz,fun h=>PellMatHost.CheckedPellRecurrence.xnClean (v Fin2.fz) h (v (Fin2.fs Fin2.fz))⟩ := by
  have d : Dioph {w:Option (Fin2 2)⊕Unit→Nat|
      MatLHS (w (Sum.inl (some Fin2.fz))) (w (Sum.inl (some (Fin2.fs Fin2.fz)))) (w (Sum.inl none)) (w (Sum.inr Unit.unit))} :=
    reindex emXN pellDioph
  apply dioCongr (@existsSmall (Option (Fin2 2)) Unit _ d)
  intro w
  change (∃ q:Unit→Nat,∃ h:1<w (some Fin2.fz),
      PellMatHost.CheckedPellRecurrence.xnClean (w (some Fin2.fz)) h (w (some (Fin2.fs Fin2.fz)))=w none ∧
      PellMatHost.CheckedPellRecurrence.ynClean (w (some Fin2.fz)) h (w (some (Fin2.fs Fin2.fz)))=q Unit.unit) ↔
    ∃ h:1<w (some Fin2.fz),PellMatHost.CheckedPellRecurrence.xnClean (w (some Fin2.fz)) h (w (some (Fin2.fs Fin2.fz)))=w none
  exact ⟨fun ⟨_,h,hx,_⟩=>⟨h,hx⟩,fun ⟨h,hx⟩=>⟨fun _=>PellMatHost.CheckedPellRecurrence.ynClean (w (some Fin2.fz)) h (w (some (Fin2.fs Fin2.fz))),h,hx,rfl⟩⟩
#print axioms pellDioph
#print axioms xnDioph
end Peanlib.CloudDiophPolynomial

namespace Peanlib.CloudDiophPolynomial
private abbrev Three := Fin2 3
private abbrev Six := Fin2 6
private abbrev PVar := Three⊕Six
private def M3 : Three := Fin2.fz
private def B3 : Three := Fin2.fs Fin2.fz
private def K3 : Three := Fin2.fs (Fin2.fs Fin2.fz)
private def W6 : Six := Fin2.fz
private def A6 : Six := Fin2.fs Fin2.fz
private def T6 : Six := Fin2.fs (Fin2.fs Fin2.fz)
private def Z6 : Six := Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz))
private def X6 : Six := Fin2.fs (Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz)))
private def Y6 : Six := Fin2.fs (Fin2.fs (Fin2.fs (Fin2.fs (Fin2.fs Fin2.fz))))
private noncomputable def emPowerPell (i:Four) : PVar :=
  match finIdx i with
  | 0=>Sum.inr A6 | 1=>Sum.inl K3 | 2=>Sum.inr X6 | _=>Sum.inr Y6
private def powerWitness (m b k w a t z x y:Nat) : Prop :=
  (∃ h:1<a,PellMatHost.CheckedPellRecurrence.xnClean a h k=x∧PellMatHost.CheckedPellRecurrence.ynClean a h k=y) ∧
  Nat.ModEq t x (y*(a-b)+m) ∧ 2*a*b=t+(b*b+1) ∧
  m<t ∧ b≤w ∧ k≤w ∧ a*a-((w+1)*(w+1)-1)*(w*z)*(w*z)=1
private theorem powerWitnessD : Dioph {v:PVar→Nat|
    powerWitness (v (Sum.inl M3)) (v (Sum.inl B3)) (v (Sum.inl K3))
      (v (Sum.inr W6)) (v (Sum.inr A6)) (v (Sum.inr T6)) (v (Sum.inr Z6))
      (v (Sum.inr X6)) (v (Sum.inr Y6))} := by
  have dp : Dioph {v:PVar→Nat|∃ h:1<v (Sum.inr A6),
      PellMatHost.CheckedPellRecurrence.xnClean (v (Sum.inr A6)) h (v (Sum.inl K3))=v (Sum.inr X6) ∧
      PellMatHost.CheckedPellRecurrence.ynClean (v (Sum.inr A6)) h (v (Sum.inl K3))=v (Sum.inr Y6)} := reindex emPowerPell pellDioph
  have dm := projection (Sum.inl M3:PVar)
  have db := projection (Sum.inl B3:PVar)
  have dk := projection (Sum.inl K3:PVar)
  have dw := projection (Sum.inr W6:PVar)
  have da := projection (Sum.inr A6:PVar)
  have dt := projection (Sum.inr T6:PVar)
  have dz := projection (Sum.inr Z6:PVar)
  have dx := projection (Sum.inr X6:PVar)
  have dy := projection (Sum.inr Y6:PVar)
  exact intersection dp
    (intersection (modEqDioph dx (addDioph (mulDioph dy (subDioph da db)) dm) dt)
      (intersection (eqDioph (mulDioph (mulDioph (constant 2) da) db)
         (addDioph dt (addDioph (mulDioph db db) (constant 1))))
       (intersection (ltDioph dm dt)
        (intersection (leDioph db dw)
          (intersection (leDioph dk dw)
            (normD (addDioph dw (constant 1)) da (mulDioph dw dz)))))))

private theorem powerWitnessExistsD : Dioph {v:Three→Nat|∃ w a t z x y:Nat,
      powerWitness (v M3) (v B3) (v K3) w a t z x y} := by
  apply dioCongr (@existsSmall Three Six _ powerWitnessD)
  intro v
  constructor
  · intro ⟨q,hq⟩
    exact ⟨q W6,q A6,q T6,q Z6,q X6,q Y6,hq⟩
  · intro ⟨w,a,t,z,x,y,h⟩
    let q:Six→Nat:=fun i=>match finIdx i with
      | 0=>w | 1=>a | 2=>t | 3=>z | 4=>x | _=>y
    exact ⟨q,h⟩

private theorem powerGraphD : Dioph {v:Three→Nat|Nat.pow (v B3) (v K3)=v M3} := by
  have dm := projection M3
  have db := projection B3
  have dk := projection K3
  have d0 := intersection (eqDioph dk (constant 0)) (eqDioph dm (constant 1))
  have d1 := intersection (eqDioph db (constant 0)) (eqDioph dm (constant 0))
  have d2 := intersection (ltDioph (constant 0) db) powerWitnessExistsD
  have dd := union d0 (intersection (ltDioph (constant 0) dk) (union d1 d2))
  apply dioCongr dd
  intro v
  have he := PellMatHost.CheckedQuadPort.eq_pow_of_pell (m:=v M3) (b:=v B3) (k:=v K3)
  constructor
  · intro h
    apply he.mpr
    cases h with
    | inl h=>exact .inl h
    | inr h=>
      refine .inr ⟨h.1,?_⟩
      cases h.2 with
      | inl h=>exact .inl h
      | inr h=>
        obtain ⟨hb,w,a,t,z,x,y,hp,hm,ht,hm2,hbw,hkw,hn⟩:=h
        obtain ⟨h1,hx,hy⟩:=hp
        exact .inr ⟨hb,w,a,t,z,h1,hx.symm ▸ hy.symm ▸ hm,ht,hm2,hbw,hkw,hn⟩
  · intro h
    obtain h:=he.mp h
    cases h with
    | inl h=>exact .inl h
    | inr h=>
      refine .inr ⟨h.1,?_⟩
      cases h.2 with
      | inl h=>exact .inl h
      | inr h=>
        obtain ⟨hb,w,a,t,z,h1,hm,ht,hm2,hbw,hkw,hn⟩:=h
        exact .inr ⟨hb,w,a,t,z,PellMatHost.CheckedPellRecurrence.xnClean a h1 (v K3),PellMatHost.CheckedPellRecurrence.ynClean a h1 (v K3),⟨h1,rfl,rfl⟩,hm,ht,hm2,hbw,hkw,hn⟩
private noncomputable def emPowerGraph {α:Type} (i:Three):Option α⊕Bool :=
  match finIdx i with
  | 0=>Sum.inl none | 1=>Sum.inr false | _=>Sum.inr true
theorem powerDioph {α:Type} {f g:(α→Nat)→Nat}
    (df:Dioph.DiophFn f) (dg:Dioph.DiophFn g) :
    Dioph.DiophFn fun v=>Nat.pow (f v) (g v) := by
  apply binaryGraph df dg Nat.pow
  exact reindex emPowerGraph powerGraphD
#print axioms powerDioph
end Peanlib.CloudDiophPolynomial
