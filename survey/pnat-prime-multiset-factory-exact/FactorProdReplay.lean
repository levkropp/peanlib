-- Self-contained FactorProdKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorProdKernel
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end FactorProdKernel



namespace FactorProdKernel
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end FactorProdKernel



namespace FactorProdKernel
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end FactorProdKernel



namespace FactorProdKernel

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end FactorProdKernel



namespace FactorProdKernel
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end FactorProdKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorProdKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorProdKernel.Term.var
  | "z" => some ``FactorProdKernel.Term.zero
  | "s" => some ``FactorProdKernel.Term.succ
  | "+" => some ``FactorProdKernel.Term.add
  | "*" => some ``FactorProdKernel.Term.mul
  | "bot" => some ``FactorProdKernel.Form.bot
  | "=" => some ``FactorProdKernel.Form.eq
  | "in" => some ``FactorProdKernel.Form.mem
  | "imp" => some ``FactorProdKernel.Form.imp
  | "all" => some ``FactorProdKernel.Form.allN
  | "allS" => some ``FactorProdKernel.Form.allS
  | "refl" => some ``FactorProdKernel.Law.refl
  | "inj" => some ``FactorProdKernel.Law.injective
  | "nz" => some ``FactorProdKernel.Law.nonzero
  | "add0" => some ``FactorProdKernel.Law.addZero
  | "addS" => some ``FactorProdKernel.Law.addSucc
  | "mul0" => some ``FactorProdKernel.Law.mulZero
  | "mulS" => some ``FactorProdKernel.Law.mulSucc
  | "?" => some ``FactorProdKernel.Proof.hole
  | "hyp" => some ``FactorProdKernel.Proof.hyp
  | "law" => some ``FactorProdKernel.Proof.law
  | "intro" => some ``FactorProdKernel.Proof.intro
  | "mp" => some ``FactorProdKernel.Proof.app
  | "dne" => some ``FactorProdKernel.Proof.dne
  | "gen" => some ``FactorProdKernel.Proof.genN
  | "genS" => some ``FactorProdKernel.Proof.genS
  | "spec" => some ``FactorProdKernel.Proof.specN
  | "specS" => some ``FactorProdKernel.Proof.specS
  | "subst" => some ``FactorProdKernel.Proof.subst
  | "ind" => some ``FactorProdKernel.Proof.ind
  | "comp" => some ``FactorProdKernel.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end FactorProdKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorProdKernel.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end FactorProdKernel.ReplayBlock


namespace FactorProdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorProdKernel.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
imp 283 10
imp 81 284
imp 285 10"
noncomputable def certificate : FactorProdKernel.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
imp 750 191
+ 148 1
= 770 127
imp 771 89
imp 756 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 493 777
imp 778 89
imp 769 779
imp 780 89
imp 781 104
imp 768 782
all 783
all 784
all 785
all 786
+ 69 1
= 788 112
imp 789 89
imp 423 790
imp 791 89
imp 792 768
all 793
all 794
all 795
all 796
= 770 17
imp 798 89
imp 756 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 493 804
imp 805 89
imp 769 806
imp 807 89
= 70 5
imp 808 809
imp 242 810
all 811
all 812
all 813
s 51
+ 815 1
* 51 512
s 817
= 816 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 51
= 519 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
* 51 127
s 832
= 816 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 51
= 364 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
* 283 512
s 847
= 169 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 17
= 519 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
= 665 512
imp 862 89
all 863
imp 864 89
v n9
* 283 866
s 867
= 169 868
imp 869 89
all 870
imp 871 89
v n10
* 1 868
+ 874 17
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 872 880
imp 881 89
* 283 519
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 690 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 751 750
* 17 112
+ 899 1
= 900 5
imp 901 89
imp 423 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 225 907
imp 908 89
imp 898 909
imp 910 89
imp 809 89
all 912
imp 913 89
* 17 127
s 915
+ 916 1
s 563
v n11
* 918 919
s 920
= 917 921
imp 922 89
all 923
imp 924 89
v n12
* 1 921
+ 927 915
= 926 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 925 933
imp 934 89
* 918 866
s 936
= 7 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 5
= 873 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 89
imp 935 951
imp 952 89
imp 953 89
imp 914 954
imp 955 89
imp 956 89
imp 911 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 882 966
imp 865 967
all 968
all 969
all 970
imp 971 104
imp 624 972
imp 861 973
imp 846 974
imp 831 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
hyp
mp 716 984 984
mp 983 985 984
intro 986
intro 987
imp 897 104
imp 882 989
all 990
all 991
imp 363 992
all 993
* 561 519
s 995
= 665 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 690 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
* 561 364
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 5
= 512 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 738
imp 1009 1025
* 563 690
s 1027
= 169 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 17
= 866 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 563 512
s 1042
= 7 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 5
= 519 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
imp 1056 104
imp 1041 1057
all 1058
= 113 112
imp 1060 89
all 1061
imp 1062 89
spec 993 17 984
spec 92 17 984
mp 1063 1064 1065
spec 1059 5 1066
spec 1026 1 1067
mp 861 1068 984
mp 624 1069 984
intro 1070
s 283
* 1072 866
s 1073
= 169 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 17
= 873 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
* 1072 519
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 690 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 104
imp 1087 1103
all 1104
all 1105
imp 756 1106
imp 993 1107
all 1108
= 2 112
imp 1110 89
all 1111
imp 1112 89
* 51 690
s 1114
= 169 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 17
= 866 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
= 7 818
imp 1129 89
all 1130
imp 1131 89
+ 823 5
= 519 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
imp 1140 104
imp 1128 1141
all 1142
all 1143
imp 1113 1144
ind 993
= 1 5
* 51 519
s 1148
= 169 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 17
= 690 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
= 7 1149
imp 1163 89
all 1164
imp 1165 89
+ 1154 5
= 690 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 1174 104
imp 1162 1175
= 7 1115
imp 1177 89
all 1178
imp 1179 89
+ 1120 5
= 866 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
imp 1188 104
imp 1128 1189
all 1190
= 7 868
imp 1192 89
all 1193
imp 1194 89
+ 874 5
= 873 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1202 89
imp 1203 104
imp 882 1204
all 1205
all 1206
= 919 462
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 460 1212
imp 1213 89
= 919 617
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 616 1219
imp 1220 89
imp 1221 104
imp 1214 1222
all 1223
all 1224
all 1225
spec 630 512 984
spec 1226 364 1227
spec 1207 0 1228
spec 1191 1 1229
spec 1176 51 1230
mp 1140 1231 984
mp 831 1232 984
refl 1
law 1234
subst 1147 1 51 1233 1235
= 816 1115
imp 1237 89
all 1238
imp 1239 89
+ 1120 51
= 866 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
* 51 866
s 1249
= 665 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 112
= 873 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
= 7 1250
imp 1264 89
all 1265
imp 1266 89
+ 1255 5
= 873 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 738
imp 1263 1276
* 51 873
s 1278
= 169 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 17
= 919 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
= 7 1279
imp 1293 89
all 1294
imp 1295 89
+ 1284 5
= 919 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 1304 104
imp 1292 1305
all 1306
* 283 919
s 1308
= 169 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 17
= 926 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
= 7 1309
imp 1323 89
all 1324
imp 1325 89
+ 1314 5
= 926 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 104
imp 1322 1335
all 1336
all 1337
v n13
= 1339 462
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 460 1344
imp 1345 89
= 1339 617
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 616 1351
imp 1352 89
imp 1353 104
imp 1346 1354
all 1355
all 1356
all 1357
spec 630 690 984
spec 1358 519 1359
spec 1338 0 1360
spec 1307 5 1361
spec 1277 51 1362
mp 1128 1363 984
mp 1248 1364 984
subst 738 51 1 1236 1365
intro 1366
intro 1367
gen 1368
gen 1369
intro 1370
mp 1145 1146 1371
* 561 873
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 5
= 919 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 89
all 1388
* 168 919
s 1390
= 7 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 5
= 926 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
= 1339 318
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 307 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
all 1417
spec 335 866 984
spec 1418 690 1419
spec 1407 17 1420
* 563 866
s 1422
= 7 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 5
= 873 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 89
all 1437
* 168 873
s 1439
= 7 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 5
= 919 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
= 926 318
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 307 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
all 1466
spec 335 690 984
spec 1467 519 1468
spec 1456 112 1469
= 112 17
s 519
s 1472
* 1473 1339
s 1474
= 917 1475
imp 1476 89
all 1477
imp 1478 89
v n14
* 1 1475
+ 1481 915
= 1480 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1479 1487
imp 1488 89
* 1473 919
s 1490
= 7 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 5
= 926 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
imp 1504 89
imp 1489 1505
imp 1506 89
imp 1507 89
imp 914 1508
imp 1509 89
imp 1510 89
imp 911 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
* 563 919
s 1519
= 169 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 17
= 926 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
+ 563 1
= 1534 690
imp 1535 89
all 1536
imp 1537 89
s 512
+ 1539 1
= 1540 866
imp 1541 89
all 1542
imp 1543 89
* 1539 926
s 1545
= 665 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 112
= 1339 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
* 1539 873
s 1560
= 7 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 5
= 919 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
* 17 364
s 1575
+ 1576 1
s 690
s 1578
* 1579 1480
s 1580
= 1577 1581
imp 1582 89
all 1583
imp 1584 89
v n15
* 1 1581
+ 1587 1575
= 1586 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1585 1593
imp 1594 89
* 1579 926
s 1596
= 7 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 5
= 1339 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1610 89
imp 1595 1611
imp 1612 89
imp 1613 89
imp 914 1614
imp 1615 89
imp 1616 89
imp 911 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1574 1625
imp 1559 1626
imp 1544 1627
+ 1472 1
= 1629 873
imp 1630 89
all 1631
imp 1632 89
* 1472 1339
s 1634
= 169 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 17
= 1480 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
* 1472 919
s 1649
= 7 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 5
= 926 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
s 866
s 1664
* 1665 1586
s 1666
= 917 1667
imp 1668 89
all 1669
imp 1670 89
v n16
* 1 1667
+ 1673 915
= 1672 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1671 1679
imp 1680 89
* 1665 1339
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 1480 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
imp 1681 1697
imp 1698 89
imp 1699 89
imp 914 1700
imp 1701 89
imp 1702 89
imp 911 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1663 1711
imp 1648 1712
imp 1633 1713
all 1714
= 665 919
imp 1716 89
all 1717
imp 1718 89
* 283 1480
s 1720
= 169 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 17
= 1586 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
* 283 926
s 1735
= 7 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 5
= 1339 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
* 918 1672
s 1750
= 917 1751
imp 1752 89
all 1753
imp 1754 89
v n17
* 1 1751
+ 1757 915
= 1756 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1755 1763
imp 1764 89
* 918 1480
s 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 5
= 1586 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1765 1781
imp 1782 89
imp 1783 89
imp 914 1784
imp 1785 89
imp 1786 89
imp 911 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1749 1795
imp 1734 1796
imp 1719 1797
all 1798
all 1799
spec 1800 127 984
spec 1715 5 1801
spec 1628 1 1802
mp 1538 1803 984
mp 1533 1804 984
mp 1436 1805 984
= 127 112
= 364 127
= 512 1
* 5 112
= 915 1
* 5 17
= 899 1
= 1534 1491
imp 1814 89
all 1815
imp 1816 89
+ 1496 364
= 926 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
= 169 1597
imp 1826 89
all 1827
imp 1828 89
+ 1602 17
= 1339 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 1610 104
imp 1837 1838
= 169 1683
imp 1840 89
all 1841
imp 1842 89
+ 1688 17
= 1480 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 1696 104
imp 1851 1852
all 1853
= 7 1721
imp 1855 89
all 1856
imp 1857 89
+ 1726 5
= 1586 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 104
imp 1734 1867
all 1868
all 1869
= 1672 462
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 460 1875
imp 1876 89
= 1672 617
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 616 1882
imp 1883 89
imp 1884 104
imp 1877 1885
all 1886
all 1887
all 1888
spec 630 919 984
spec 1889 873 1890
spec 1870 1539 1891
spec 1854 1 1892
spec 1839 127 1893
mp 1504 1894 984
mp 1825 1895 984
* 127 1
= 1897 17
imp 1898 89
all 1899
imp 1900 89
= 112 0
imp 1902 191
= 732 17
imp 1904 89
imp 730 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 359 1910
imp 1911 89
imp 1903 1912
imp 1913 89
= 238 5
imp 1914 1915
imp 1901 1916
all 1917
spec 813 5 984
spec 1918 1 1919
spec 811 17 1920
mp 914 1921 984
mp 911 1922 984
subst 1813 1 127 1896 1923
= 70 899
= 1 127
= 665 1650
imp 1927 89
all 1928
imp 1929 89
+ 1655 112
= 926 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
= 562 1635
imp 1939 89
all 1940
imp 1941 89
+ 1640 127
= 1480 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
* 1578 1480
s 1951
= 1534 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 364
= 1586 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
* 1578 926
s 1966
= 7 1967
imp 1968 89
all 1969
imp 1970 89
* 1 1967
+ 1972 5
= 1339 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1971 1978
imp 1979 89
= 127 1
imp 1980 1981
imp 1965 1982
* 1664 1586
s 1984
= 169 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 1672 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1664 1339
s 1999
= 7 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 5
= 1480 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 104
imp 1998 2014
all 2015
+ 519 1
= 2017 873
imp 2018 89
all 2019
imp 2020 89
= 2017 1472
imp 2022 89
all 2023
imp 2024 89
+ 690 1
= 2026 1578
imp 2027 89
all 2028
imp 2029 89
+ 1578 1
= 2031 5
imp 2032 89
all 2033
imp 2034 89
= 2026 5
imp 2036 89
all 2037
imp 2038 89
imp 2035 2039
imp 2030 2040
+ 866 1
= 2042 17
imp 2043 89
all 2044
imp 2045 89
= 2042 5
imp 2047 89
all 2048
imp 2049 89
imp 108 2050
imp 2046 2051
all 2052
spec 125 512 984
spec 2053 1539 2054
spec 2041 866 2055
spec 102 512 984
mp 2025 2056 2057
mp 1633 2058 984
mp 2021 984 2059
spec 2016 112 2060
spec 1983 17 2061
mp 1950 2062 984
mp 1938 2063 984
refl 112
law 2065
subst 1926 112 17 2064 2066
refl 1812
law 2068
subst 1925 17 112 2067 2069
subst 1811 1812 127 1924 2070
= 1540 1475
imp 2072 89
all 2073
imp 2074 89
+ 1481 512
= 1480 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
= 1629 1581
imp 2084 89
all 2085
imp 2086 89
+ 1587 519
= 1586 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
= 7 1581
imp 2096 89
all 2097
imp 2098 89
+ 1587 5
= 1586 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 1809
imp 2095 2108
= 169 1667
imp 2110 89
all 2111
imp 2112 89
+ 1673 17
= 1672 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
= 7 1667
imp 2122 89
all 2123
imp 2124 89
+ 1673 5
= 1672 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 2133 104
imp 2121 2134
all 2135
* 283 1672
s 2137
= 169 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 17
= 1756 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 2138
imp 2152 89
all 2153
imp 2154 89
+ 2143 5
= 1756 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 104
imp 2151 2164
all 2165
all 2166
v n18
= 2168 462
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 460 2173
imp 2174 89
= 2168 617
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 616 2180
imp 2181 89
imp 2182 104
imp 2175 2183
all 2184
all 2185
all 2186
spec 630 1339 984
spec 2187 926 2188
spec 2167 1539 2189
spec 2136 364 2190
spec 2109 1810 2191
mp 2083 2192 984
mp 1489 2193 984
subst 1809 1810 127 2071 2194
intro 2195
mp 1504 984 984
intro 2197
intro 2198
mp 1506 984 2199
intro 2200
dne 2201
mp 1504 2196 2202
intro 2203
mp 1489 984 984
intro 2205
intro 2206
mp 1506 984 2207
intro 2208
dne 2209
mp 1489 2204 2210
intro 2211
mp 1507 984 984
intro 2213
intro 2214
mp 1509 984 2215
intro 2216
dne 2217
mp 1507 2212 2218
intro 2219
mp 914 984 984
intro 2221
intro 2222
mp 1509 984 2223
intro 2224
dne 2225
mp 914 2220 2226
intro 2227
mp 1510 984 984
intro 2229
intro 2230
mp 1512 984 2231
intro 2232
dne 2233
mp 1510 2228 2234
intro 2235
mp 911 984 984
intro 2237
intro 2238
mp 1512 984 2239
intro 2240
dne 2241
mp 911 2236 2242
intro 2243
mp 1513 2244 984
mp 1808 984 2245
intro 2246
gen 2247
mp 1515 984 2248
intro 2249
dne 2250
mp 1807 984 2251
intro 2252
gen 2253
mp 1518 1806 2254
intro 2255
dne 2256
mp 1471 984 2257
intro 2258
gen 2259
mp 1438 1470 2260
intro 2261
dne 2262
mp 37 984 2263
intro 2264
gen 2265
mp 1389 1421 2266
intro 2267
dne 2268
intro 2269
intro 2270
gen 2271
gen 2272
intro 2273
intro 2274
gen 2275
mp 1109 1372 2276
mp 994 1071 2277
intro 2278
intro 2279
intro 2280
intro 2281
intro 2282
gen 2283
gen 2284
gen 2285
gen 2286
gen 2287
gen 2288
gen 2289
mp 983 988 2290
intro 2291
= 148 17
imp 1902 89
= 146 1
= 146 1897
= 732 112
imp 2297 89
imp 730 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 359 2303
imp 2304 89
imp 1903 2305
imp 2306 89
imp 1902 751
= 147 112
imp 2309 89
imp 730 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 359 2315
imp 2316 89
imp 2308 2317
imp 2318 89
= 127 0
imp 2320 750
= 216 364
imp 2322 89
all 2323
imp 2324 89
= 7 512
imp 2326 89
all 2327
imp 2328 89
* 364 112
+ 2330 1
= 2331 127
imp 2332 89
imp 2329 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2325 2338
imp 2339 89
imp 2321 2340
imp 2341 89
imp 2320 191
* 364 5
+ 2344 1
= 2345 127
imp 2346 89
imp 2329 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2325 2352
imp 2353 89
imp 2343 2354
imp 2355 89
imp 2356 738
imp 2342 2357
= 364 0
imp 2359 751
= 216 512
imp 2361 89
all 2362
imp 2363 89
= 7 519
imp 2365 89
all 2366
imp 2367 89
* 512 17
+ 2369 1
= 2370 364
imp 2371 89
imp 2368 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2364 2377
imp 2378 89
imp 2360 2379
imp 2380 89
imp 2359 191
* 512 5
+ 2383 1
= 2384 364
imp 2385 89
imp 2368 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2364 2391
imp 2392 89
imp 2382 2393
imp 2394 89
imp 2395 104
imp 2381 2396
all 2397
= 757 512
imp 2399 89
imp 756 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 493 2405
imp 2406 89
imp 752 2407
imp 2408 89
= 770 512
imp 2410 89
imp 756 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 493 2416
imp 2417 89
imp 769 2418
imp 2419 89
imp 2420 104
imp 2409 2421
all 2422
all 2423
spec 786 17 984
spec 2424 112 2425
spec 2398 5 2426
spec 2358 1 2427
mp 2319 2428 984
+ 238 0
= 2430 17
imp 2431 89
imp 359 2432
imp 2433 89
imp 2320 751
* 364 17
+ 2436 1
= 2437 127
imp 2438 89
imp 2329 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2325 2444
imp 2445 89
imp 2435 2446
imp 2447 89
imp 2300 2448
imp 2349 2381
all 2450
= 788 364
imp 2452 89
imp 423 2453
imp 2454 89
imp 2455 2409
all 2456
all 2457
spec 796 17 984
spec 2458 112 2459
spec 2451 1 2460
spec 2449 0 2461
= 0 112
imp 2463 89
= 2 127
imp 2465 89
all 2466
imp 2467 89
= 0 1
imp 2469 89
imp 2470 229
imp 97 2471
spec 210 0 984
spec 2472 112 2473
spec 97 112 984
mp 2468 2474 2475
refl 0
law 2477
subst 191 0 112 984 2478
mp 1902 984 2479
intro 2480
mp 2464 2476 2481
mp 359 984 2482
+ 731 0
= 2484 1
* 1 112
= 1 731
* 1 127
= 1897 2488
spec 66 112 984
spec 2489 1 2490
refl 238
law 2492
subst 2487 238 2486 2491 2493
+ 2486 0
add0 2486
law 2496
+ 1 0
= 2484 2498
refl 2430
law 2500
subst 2499 238 2486 2491 2501
subst 2485 2495 2486 2497 2502
subst 2485 2486 238 2494 2503
subst 2485 238 17 984 2504
mp 2431 2483 2505
intro 2506
mp 2434 2462 2507
mp 2307 2429 2508
refl 148
law 2510
subst 2296 5 1 2509 2511
subst 2295 238 17 984 2512
mp 2293 984 2513
intro 2514
* 0 5
* 0 17
= 2517 1
= 2516 1
= 2516 64
subst 1926 112 0 984 2066
refl 48
law 2522
subst 2520 0 112 2521 2523
subst 2519 238 17 984 2524
= 1 2516
spec 49 1 984
subst 2526 48 0 2527 2523
spec 49 5 984
subst 2518 0 48 2528 2529
subst 2518 48 17 2525 2530
* 1 17
= 146 2532
subst 2533 112 0 984 2511
subst 2295 2516 17 2531 2534
mp 2293 984 2535
intro 2536
mp 2294 2515 2537
intro 2538
dne 2539
mp 2293 984 2540
intro 2541
gen 2542
mp 241 984 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
mp 814 2292 2551
intro 2552
= 0 17
imp 229 2470
spec 189 0 984
spec 2555 17 2556
= 216 168
imp 2558 89
all 2559
imp 2560 89
imp 186 229
imp 2561 2562
imp 108 229
imp 225 2564
all 2565
spec 125 51 984
spec 2566 193 2567
spec 2563 17 2568
imp 97 220
spec 175 0 984
spec 2570 1 2571
spec 97 1 984
mp 97 2572 2573
mp 220 2569 2574
mp 423 984 984
intro 2576
intro 2577
mp 791 984 2578
intro 2579
dne 2580
mp 423 2575 2581
mp 493 2557 2582
= 1 112
refl 17
law 2585
subst 2584 17 0 984 2586
mp 2554 2583 2587
intro 2588
dne 2589
intro 2590
mp 752 984 2591
spec 762 1 984
mp 792 2593 984
intro 2594
intro 2595
mp 765 2592 2596
intro 2597
intro 2598
gen 2599
gen 2600
gen 2601
gen 2602
mp 797 2553 2603
intro 2604
imp 750 89
mp 765 984 984
intro 2607
intro 2608
mp 767 984 2609
intro 2610
dne 2611
imp 2554 89
spec 2472 17 2473
spec 97 17 984
mp 1113 2614 2615
subst 191 0 17 984 2478
mp 750 984 2617
intro 2618
mp 2613 2616 2619
mp 493 2612 2620
= 147 364
imp 2622 89
imp 730 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 359 2628
imp 2629 89
imp 2308 2630
mp 2629 984 984
intro 2632
intro 2633
mp 2631 984 2634
intro 2635
dne 2636
mp 359 2637 2482
imp 1471 187
+ 721 5
= 2640 364
imp 2641 89
imp 511 2642
imp 2643 89
* 364 127
+ 2645 17
= 2646 512
imp 2647 89
imp 865 2648
imp 2649 89
= 2331 512
imp 2651 89
imp 2329 2652
imp 2653 89
imp 1807 739
imp 2655 89
imp 2654 2656
imp 2650 2657
= 562 519
imp 2659 89
all 2660
imp 2661 89
* 512 364
+ 2663 112
= 2664 519
imp 2665 89
imp 2662 2666
imp 2667 89
= 2384 519
imp 2669 89
imp 2368 2670
imp 2671 89
= 364 5
= 112 1
imp 2674 89
imp 2673 2675
imp 2676 89
imp 2672 2677
imp 2668 2678
all 2679
= 665 690
imp 2681 89
all 2682
imp 2683 89
* 519 512
+ 2685 17
= 2686 690
imp 2687 89
imp 2684 2688
imp 2689 89
= 7 690
imp 2691 89
all 2692
imp 2693 89
* 519 5
+ 2695 1
= 2696 690
imp 2697 89
imp 2694 2698
imp 2699 89
= 512 5
imp 2701 739
imp 2702 89
imp 2700 2703
imp 2690 2704
all 2705
all 2706
= 665 866
imp 2708 89
all 2709
imp 2710 89
* 690 112
+ 2712 17
= 2713 866
imp 2714 89
imp 2711 2715
imp 2716 89
= 7 866
imp 2718 89
all 2719
imp 2720 89
* 690 5
+ 2722 1
= 2723 866
imp 2724 89
imp 2721 2725
imp 2726 89
imp 2727 741
imp 2717 2728
all 2729
all 2730
all 2731
= 722 873
imp 2733 89
imp 720 2734
imp 2735 89
= 732 873
imp 2737 89
imp 730 2738
imp 2739 89
imp 2740 741
imp 2736 2741
all 2742
all 2743
all 2744
all 2745
spec 748 364 984
spec 2746 127 2747
spec 2732 112 2748
spec 2707 5 2749
spec 2680 17 2750
spec 2658 1 2751
mp 2644 2752 984
mp 2625 2753 984
mp 1471 984 984
intro 2755
intro 2756
mp 2639 2754 2757
intro 2758
dne 2759
intro 2760
mp 2622 984 984
intro 2762
intro 2763
mp 2624 984 2764
intro 2765
dne 2766
mp 2622 2761 2767
intro 2768
mp 730 984 984
intro 2770
intro 2771
mp 2624 984 2772
intro 2773
dne 2774
mp 730 2769 2775
intro 2776
mp 2625 2777 984
mp 1471 984 2778
intro 2779
gen 2780
mp 2627 2638 2781
intro 2782
dne 2783
intro 2784
mp 758 984 984
intro 2786
intro 2787
mp 760 984 2788
intro 2789
dne 2790
mp 758 2785 2791
intro 2792
mp 756 984 984
intro 2794
intro 2795
mp 760 984 2796
intro 2797
dne 2798
mp 756 2793 2799
intro 2800
mp 761 2801 984
mp 37 984 2802
intro 2803
gen 2804
mp 763 2621 2805
intro 2806
dne 2807
mp 104 984 2808
intro 2809
mp 769 984 984
intro 2811
intro 2812
mp 780 984 2813
intro 2814
dne 2815
mp 750 2816 984
subst 1147 1 0 2817 1235
mp 752 984 984
intro 2819
intro 2820
mp 767 984 2821
intro 2822
dne 2823
mp 750 2824 984
subst 738 0 1 2818 2825
mp 104 984 2826
intro 2827
mp 2606 2810 2828
intro 2829
dne 2830
intro 2831
intro 2832
gen 2833
gen 2834
gen 2835
gen 2836
mp 787 2605 2837
intro 2838
= 364 193
imp 2840 89
all 2841
spec 337 127 984
= 216 283
imp 2844 89
all 2845
imp 2846 89
= 216 561
imp 2848 89
all 2849
imp 2850 89
= 562 5
imp 2852 89
all 2853
imp 2854 89
imp 2855 229
imp 2851 2856
spec 2566 168 2567
spec 2857 127 2858
spec 2570 17 2571
mp 1113 2860 2615
mp 2847 2859 2861
mp 720 984 984
intro 2863
intro 2864
mp 725 984 2865
intro 2866
dne 2867
mp 720 2862 2868
mp 2325 2843 2869
= 127 17
imp 737 89
imp 2871 2872
imp 2873 89
= 562 6
imp 2875 89
all 2876
imp 2877 89
* 193 127
+ 2879 112
= 2880 512
imp 2881 89
imp 2878 2882
imp 2883 89
* 193 17
+ 2885 5
= 2886 512
imp 2887 89
imp 173 2888
imp 2889 89
= 113 364
imp 2891 89
all 2892
imp 2893 89
+ 364 1
= 2895 112
imp 2896 89
all 2897
imp 2898 89
+ 512 1
= 2900 5
imp 2901 89
all 2902
imp 2903 89
= 8 512
imp 2905 89
all 2906
imp 2907 89
= 364 1
imp 2908 2909
imp 2904 2910
spec 214 127 984
spec 2911 17 2912
= 665 168
imp 2914 89
all 2915
imp 2916 89
* 6 112
+ 2918 17
= 2919 519
+ 58 127
= 2921 519
imp 2922 363
imp 2920 2923
imp 2917 2924
= 562 283
imp 2926 89
all 2927
imp 2928 89
* 168 5
+ 2930 112
= 2931 690
* 168 1
+ 2933 364
= 2934 690
imp 2935 204
imp 2932 2936
imp 2929 2937
all 2938
= 1534 561
imp 2940 89
all 2941
imp 2942 89
* 283 5
+ 2944 127
= 2945 866
= 587 866
imp 2947 204
imp 2946 2948
imp 2943 2949
all 2950
all 2951
= 569 873
= 572 873
imp 2954 204
imp 2953 2955
imp 567 2956
all 2957
all 2958
all 2959
= 569 919
= 572 919
imp 2962 204
imp 2961 2963
imp 567 2964
all 2965
all 2966
all 2967
all 2968
spec 581 512 984
spec 2969 1 2970
spec 2960 5 2971
spec 2952 112 2972
spec 2939 17 2973
spec 2925 127 2974
mp 173 2975 984
mp 2887 2976 984
mp 2881 2977 984
mp 2899 2913 2978
= 1534 168
imp 2980 89
all 2981
imp 2982 89
* 6 364
+ 2984 127
= 2985 519
+ 58 17
= 2987 519
imp 2988 2908
imp 2986 2989
imp 2983 2990
= 1540 283
imp 2992 89
all 2993
imp 2994 89
+ 2930 364
= 2996 690
+ 2933 112
= 2998 690
imp 2999 204
imp 2997 3000
imp 2995 3001
all 3002
= 1629 561
imp 3004 89
all 3005
imp 3006 89
+ 2944 512
= 3008 866
imp 3009 2948
imp 3007 3010
all 3011
all 3012
spec 2960 112 2971
spec 3013 5 3014
spec 3003 127 3015
spec 2991 17 3016
mp 2878 3017 984
mp 2881 3018 984
mp 2887 3019 984
mp 2894 2979 3020
mp 2871 984 3021
+ 2879 5
= 2880 3023
+ 1 127
= 3025 42
imp 3026 2871
+ 1 364
= 3028 13
imp 3029 2673
all 3030
spec 46 112 984
spec 3031 5 3032
spec 3027 2879 3033
= 2985 1
= 519 1
= 2919 2987
= 1 364
refl 127
law 3039
subst 3038 127 17 3021 3040
refl 2886
law 3042
subst 3037 17 127 3041 3043
= 1 2919
subst 3045 2886 512 984 3043
subst 3036 2886 3023 3044 3046
subst 3035 512 3023 3047 984
mp 3024 3034 3048
mp 737 3022 3049
intro 3050
intro 3051
mp 2887 984 984
intro 3053
intro 3054
mp 2889 984 3055
intro 3056
dne 3057
mp 2887 3052 3058
intro 3059
mp 173 984 984
intro 3061
intro 3062
mp 2889 984 3063
intro 3064
dne 3065
mp 173 3060 3066
intro 3067
= 665 5
imp 3069 89
all 3070
imp 3071 89
+ 2486 17
= 3073 519
imp 3074 89
imp 3072 3075
imp 3076 89
subst 3077 364 193 984 984
mp 2890 3068 3078
intro 3079
mp 2881 984 984
intro 3081
intro 3082
mp 2883 984 3083
intro 3084
dne 3085
mp 2881 3080 3086
intro 3087
mp 2878 984 984
intro 3089
intro 3090
mp 2883 984 3091
intro 3092
dne 3093
mp 2878 3088 3094
intro 3095
= 1534 5
imp 3097 89
all 3098
imp 3099 89
* 1 364
+ 3101 127
= 3102 519
imp 3103 89
imp 3100 3104
imp 3105 89
subst 3106 364 193 984 984
mp 2884 3096 3107
mp 2874 984 3108
intro 3109
gen 3110
mp 2842 2870 3111
intro 3112
dne 3113
intro 3114
intro 3115
gen 3116
gen 3117
gen 3118
gen 3119
gen 3120
gen 3121
mp 749 2839 3122
intro 3123
imp 363 268
imp 229 3125
all 3126
+ 364 17
+ 3128 1
= 3129 5
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
imp 229 3137
imp 3138 89
imp 3139 89
all 3140
+ 512 112
+ 3142 1
= 3143 5
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 271 3148
imp 3149 89
imp 3150 89
imp 229 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
spec 281 113 984
spec 3156 5 3157
* 563 5
s 3159
= 562 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 127
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
= 169 519
imp 3174 89
all 3175
imp 3176 89
* 168 690
s 3178
= 7 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 5
= 866 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 325
imp 3177 3193
all 3194
all 3195
imp 3196 89
imp 3173 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 699 650
imp 683 3206
all 3207
all 3208
imp 3209 89
all 3210
= 2895 5
imp 3212 89
all 3213
imp 3214 89
= 8 364
imp 3216 89
all 3217
imp 3218 89
imp 3219 268
imp 229 3220
all 3221
imp 3192 650
imp 3177 3223
all 3224
all 3225
imp 3226 89
all 3227
imp 3228 89
imp 2904 3229
imp 3222 3230
imp 229 3231
= 2017 5
imp 3233 89
all 3234
imp 3235 89
* 168 866
s 3237
= 7 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 5
= 873 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 650
imp 511 3252
all 3253
all 3254
imp 3255 89
all 3256
imp 3257 89
imp 3236 3258
imp 271 3259
imp 229 3260
all 3261
= 919 521
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 518 3267
imp 3268 89
imp 3269 650
imp 511 3270
all 3271
all 3272
imp 3273 89
all 3274
imp 3275 89
imp 2039 3276
imp 271 3277
imp 229 3278
all 3279
all 3280
spec 663 127 984
spec 3281 112 3282
spec 3262 17 3283
spec 3232 1 3284
mp 229 3285 984
mp 3127 3286 984
= 2895 3128
imp 3288 89
all 3289
imp 3290 89
= 2900 3142
imp 3292 89
all 3293
imp 3294 89
imp 3147 2904
imp 3295 3296
= 2017 17
imp 3298 89
all 3299
imp 3300 89
imp 108 3236
imp 3301 3302
all 3303
+ 127 5
spec 125 127 984
spec 3304 3305 3306
spec 3297 1 3307
= 3305 3305
spec 3289 5 984
refl 3305
law 3311
mp 3309 3310 3312
intro 3313
mp 3291 3308 3314
mp 3133 3315 984
mp 3215 3287 3316
* 1539 5
s 3318
= 1534 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 364
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
= 169 690
imp 3333 89
all 3334
imp 3335 89
imp 3251 325
imp 3336 3337
all 3338
all 3339
imp 3340 89
imp 3332 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
* 563 112
s 3350
= 562 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 127
= 5 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
= 7 381
imp 3365 89
all 3366
imp 3367 89
* 1 381
+ 3369 5
= 127 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
= 112 3370
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3368 3382
imp 3383 89
imp 3377 3384
imp 3177 3385
all 3386
all 3387
imp 3388 89
imp 3364 3389
imp 3390 89
imp 3391 89
all 3392
imp 3219 416
imp 229 3394
all 3395
imp 2908 497
imp 229 3397
all 3398
* 1539 127
s 3400
= 169 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 17
= 5 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
= 364 521
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 518 3419
imp 3420 89
imp 3421 535
imp 3336 3422
all 3423
all 3424
imp 3425 89
imp 3414 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 264 3431
imp 3399 3432
imp 493 3433
imp 264 368
imp 229 3435
all 3436
= 169 384
imp 3438 89
all 3439
imp 3440 89
* 1 384
+ 3442 17
= 5 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
= 512 692
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 689 3455
imp 3456 89
= 112 692
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 689 3462
imp 3463 89
imp 3457 3464
imp 511 3465
all 3466
all 3467
imp 3468 89
imp 3450 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 363 3474
imp 3437 3475
imp 359 3476
all 3477
spec 551 1 984
spec 550 5 3479
spec 3478 112 3480
spec 3434 17 3481
mp 225 3482 984
mp 3396 3483 984
= 3143 17
imp 3485 89
all 3486
imp 3487 89
= 113 3142
imp 3489 89
all 3490
imp 3491 89
+ 519 127
= 128 3493
imp 3494 89
all 3495
imp 3496 89
+ 3493 1
= 3498 5
imp 3499 89
all 3500
imp 3501 89
imp 3502 635
imp 3497 3503
= 2895 17
imp 3505 89
all 3506
imp 3507 89
imp 108 3215
imp 3508 3509
all 3510
spec 125 17 984
spec 3511 3128 3512
spec 3504 5 3513
+ 17 364
= 3515 3128
spec 3490 364 984
+ 1 112
= 113 3518
spec 15 17 984
spec 3519 364 3520
mp 3516 3517 3521
intro 3522
mp 3492 3514 3523
mp 3488 3524 984
mp 117 3484 3525
* 1472 5
s 3527
= 1540 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 512
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
= 169 866
imp 3542 89
all 3543
imp 3544 89
imp 1453 325
imp 3545 3546
all 3547
all 3548
imp 3549 89
imp 3541 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
spec 3556 1 984
imp 3192 3384
imp 3177 3560
all 3561
all 3562
imp 3563 89
imp 3364 3564
imp 3565 89
spec 3344 17 984
mp 3364 984 984
= 7 848
imp 3569 89
all 3570
imp 3571 89
+ 853 5
= 364 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
= 127 3573
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3572 3585
imp 3586 89
imp 3580 3587
imp 2684 3588
= 364 692
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 689 3594
imp 3595 89
imp 3457 3596
imp 3545 3597
all 3598
spec 3599 5 984
spec 3589 1 3600
mp 3177 3601 984
imp 1203 3580
imp 2684 3603
imp 1453 3457
imp 3545 3605
all 3606
spec 3607 5 984
spec 3604 1 3608
mp 3177 3609 984
mp 3192 3610 984
mp 3377 3602 3611
intro 3612
intro 3613
gen 3614
gen 3615
mp 3563 3568 3616
intro 3617
mp 3566 3567 3618
intro 3619
mp 3346 3559 3620
intro 3621
intro 3622
mp 3388 984 984
intro 3624
intro 3625
mp 3390 984 3626
intro 3627
dne 3628
mp 3388 3623 3629
intro 3630
intro 3568
intro 3632
mp 3390 984 3633
intro 3634
dne 3635
mp 3364 3631 3636
intro 3637
mp 3391 3638 984
mp 3558 984 3639
intro 3640
gen 3641
mp 3393 3526 3642
intro 3643
dne 3644
mp 3349 984 3645
intro 3646
gen 3647
mp 3211 3317 3648
intro 3649
dne 3650
intro 3651
mp 3133 984 984
intro 3653
intro 3654
mp 3135 984 3655
intro 3656
dne 3657
mp 3133 3652 3658
intro 3659
mp 3127 984 984
intro 3661
intro 3662
mp 3135 984 3663
intro 3664
dne 3665
mp 3127 3660 3666
intro 3667
mp 3136 984 984
intro 3669
intro 3670
mp 3138 984 3671
intro 3672
dne 3673
mp 3136 3668 3674
intro 3675
mp 229 984 984
intro 3677
intro 3678
mp 3138 984 3679
intro 3680
dne 3681
mp 229 3676 3682
intro 3683
mp 3139 3684 984
mp 3205 984 3685
intro 3686
gen 3687
mp 3141 3158 3688
intro 3689
dne 3690
gen 3691
gen 3692
gen 3693
gen 3694
mp 716 3124 3695
intro 3696
= 169 127
imp 3698 89
all 3699
imp 3700 89
imp 699 3384
imp 3701 3702
all 3703
all 3704
imp 3705 89
all 3706
imp 3707 89
imp 264 3708
all 3709
= 25 17
imp 3711 89
all 3712
imp 3713 89
spec 3709 5 984
spec 92 5 984
mp 3714 3715 3716
intro 3717
= 169 561
imp 3719 89
all 3720
imp 3721 89
imp 3722 3702
all 3723
all 3724
imp 3725 89
all 3726
imp 3727 89
imp 423 3728
imp 3709 3729
all 3730
= 2 17
imp 3732 89
all 3733
imp 3734 89
= 169 0
imp 3736 89
all 3737
imp 3738 89
imp 3739 651
all 3740
all 3741
imp 3742 89
all 3743
imp 3744 89
imp 3735 3745
ind 3709
= 512 3370
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3368 3752
imp 3753 89
= 0 318
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 307 3759
imp 3760 89
imp 3754 3761
imp 3739 3762
all 3763
all 3764
spec 3743 0 984
= 169 17
imp 3767 89
all 3768
imp 3769 89
spec 181 5 984
= 665 0
imp 3772 89
all 3773
imp 3774 89
imp 97 3072
imp 3775 3776
= 562 17
imp 3778 89
all 3779
imp 3780 89
imp 108 2855
imp 3781 3782
all 3783
spec 125 6 984
spec 3784 0 3785
spec 3777 5 3786
mp 3739 3787 984
spec 97 5 984
mp 3735 3788 3789
mp 3770 3771 3790
intro 3791
dne 3792
intro 3793
intro 3794
gen 3795
gen 3796
mp 3765 3766 3797
intro 3798
intro 3799
mp 3746 3747 3800
mp 264 984 984
= 169 563
imp 3803 89
all 3804
imp 3805 89
imp 3192 535
imp 3806 3807
all 3808
all 3809
imp 3810 89
all 3811
imp 3812 89
= 519 3573
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3572 3818
imp 3819 89
imp 3820 89
all 3821
imp 699 89
all 3823
imp 3824 89
= 866 318
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 307 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
all 3835
spec 335 364 984
spec 3836 127 3837
spec 3825 5 3838
= 169 1539
imp 3840 89
all 3841
imp 3842 89
imp 3251 3464
imp 3843 3844
all 3845
all 3846
imp 3847 89
all 3848
imp 3849 89
= 169 1011
imp 3851 89
all 3852
imp 3853 89
+ 1016 17
= 5 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3596 3464
imp 683 3863
all 3864
all 3865
imp 3866 89
imp 3862 3867
imp 3868 89
imp 3869 89
all 3870
= 59 512
imp 3872 89
all 3873
imp 3874 89
imp 3219 3875
imp 229 3876
all 3877
= 169 1043
imp 3879 89
all 3880
imp 3881 89
+ 1048 17
= 5 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
= 512 3185
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3183 3895
imp 3896 89
= 112 3185
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3183 3902
imp 3903 89
imp 3897 3904
imp 3177 3905
all 3906
all 3907
imp 3908 89
imp 3890 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3219 3914
imp 3878 3915
imp 2325 3916
= 59 519
imp 3918 89
all 3919
imp 3920 89
imp 264 3921
imp 229 3922
all 3923
= 169 884
imp 3925 89
all 3926
imp 3927 89
+ 889 17
= 5 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
= 519 3244
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3242 3941
imp 3942 89
= 112 3244
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3242 3948
imp 3949 89
imp 3943 3950
imp 511 3951
all 3952
all 3953
imp 3954 89
imp 3936 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 2908 3960
imp 3924 3961
imp 2364 3962
all 3963
= 690 521
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 518 3969
imp 3970 89
imp 3971 535
imp 511 3972
all 3973
all 3974
imp 3975 89
imp 507 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 264 3981
imp 500 3982
imp 493 3983
all 3984
all 3985
spec 551 5 984
spec 3986 112 3987
spec 3964 17 3988
spec 3917 1 3989
mp 359 3990 984
= 8 519
imp 3992 89
all 3993
imp 3994 89
imp 3995 3875
imp 229 3996
spec 3997 1 984
mp 229 3998 984
= 128 512
imp 4000 89
all 4001
imp 4002 89
= 25 364
imp 4004 89
all 4005
imp 4006 89
imp 3215 108
imp 4007 4008
spec 125 1 984
spec 124 112 4010
spec 4009 364 4011
mp 363 4012 984
mp 4003 4013 984
mp 2908 3999 4014
intro 4015
intro 4016
gen 4017
mp 371 3991 4018
= 2017 127
imp 4020 89
all 4021
imp 4022 89
= 25 690
imp 4024 89
all 4025
imp 4026 89
imp 2039 108
imp 4027 4028
spec 124 512 4010
spec 4029 112 4030
= 7 996
imp 4032 89
all 4033
imp 4034 89
+ 1001 5
= 690 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
= 8 690
imp 4044 89
all 4045
imp 4046 89
imp 4043 4047
= 8 866
imp 4049 89
all 4050
imp 4051 89
imp 3192 4052
all 4053
= 873 318
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 307 4059
imp 4060 89
= 8 873
imp 4062 89
all 4063
imp 4064 89
imp 4061 4065
all 4066
all 4067
spec 556 512 984
spec 4068 364 4069
spec 4054 17 4070
spec 4048 1 4071
mp 3820 4072 984
mp 3995 4031 4073
mp 4023 4074 984
mp 363 4019 4075
= 169 1472
imp 4077 89
all 4078
imp 4079 89
imp 1453 3904
imp 4080 4081
all 4082
all 4083
imp 4084 89
all 4085
imp 4086 89
spec 4085 1 984
= 5 364
imp 4089 89
= 665 519
imp 4091 89
all 4092
imp 4093 89
* 283 690
s 4095
= 7 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 5
= 512 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
= 127 4102
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4100 4114
imp 4115 89
imp 4109 4116
imp 4094 4117
= 364 3244
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 3242 4123
imp 4124 89
imp 3943 4125
imp 3336 4126
all 4127
spec 4128 5 984
spec 4118 1 4129
mp 683 4130 984
* 283 873
s 4132
= 7 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 5
= 919 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
imp 4146 4109
imp 4094 4147
imp 1404 3943
imp 3336 4149
all 4150
spec 4151 5 984
spec 4148 1 4152
mp 683 4153 984
mp 3251 4154 984
mp 3596 4131 4155
intro 4156
= 25 512
imp 4158 89
all 4159
imp 4160 89
imp 739 3072
imp 121 4162
spec 210 5 984
spec 4163 364 4164
= 665 6
imp 4166 89
all 4167
imp 4168 89
imp 4169 121
spec 252 5 984
spec 4170 364 4171
mp 3843 4172 984
mp 4161 4165 4173
mp 4090 4174 984
mp 683 4157 4175
mp 3464 984 4176
intro 4177
* 6 690
s 4179
= 169 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 17
= 127 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
= 1 17
refl 5
law 4195
subst 4194 5 364 984 4196
* 1539 866
s 4198
= 7 4199
imp 4200 89
all 4201
imp 4202 89
* 1 4199
+ 4204 5
= 873 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4203 4210
imp 4211 89
* 1472 690
s 4213
= 7 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 5
= 127 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
= 562 4199
imp 4228 89
all 4229
imp 4230 89
+ 4204 127
= 873 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
* 1472 873
s 4240
= 1534 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 364
= 919 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
= 7 4241
imp 4255 89
all 4256
imp 4257 89
+ 4246 5
= 919 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 1981
imp 4254 4267
* 1578 919
s 4269
= 169 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 17
= 926 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
= 7 4270
imp 4284 89
all 4285
imp 4286 89
+ 4275 5
= 926 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 104
imp 4283 4296
all 4297
= 169 1736
imp 4299 89
all 4300
imp 4301 89
+ 1741 17
= 1339 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 1749 104
imp 4310 4311
all 4312
all 4313
= 1480 462
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 460 4319
imp 4320 89
= 1480 617
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 616 4326
imp 4327 89
imp 4328 104
imp 4321 4329
all 4330
all 4331
all 4332
spec 630 866 984
spec 4333 690 4334
spec 4314 364 4335
spec 4298 112 4336
spec 4268 1 4337
mp 4239 4338 984
mp 4212 4339 984
subst 4227 112 1 4340 984
intro 4341
* 6 873
s 4343
= 169 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 17
= 919 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
= 1 512
refl 364
law 4359
subst 4358 364 5 4197 4360
subst 4357 5 364 4361 984
mp 4212 4342 4362
subst 4193 364 5 4197 4363
mp 3464 984 4364
intro 4365
mp 4090 4178 4366
intro 4367
dne 4368
intro 4369
intro 4370
gen 4371
gen 4372
mp 3847 4088 4373
intro 4374
intro 4375
mp 3866 984 984
intro 4377
intro 4378
mp 3868 984 4379
intro 4380
dne 4381
mp 3866 4376 4382
intro 4383
mp 3862 984 984
intro 4385
intro 4386
mp 3868 984 4387
intro 4388
dne 4389
mp 3862 4384 4390
intro 4391
mp 3869 4392 984
mp 4087 984 4393
intro 4394
gen 4395
mp 3871 4076 4396
intro 4397
dne 4398
mp 3850 984 4399
intro 4400
gen 4401
mp 3822 3839 4402
intro 4403
dne 4404
mp 3813 984 4405
intro 4406
gen 4407
mp 3707 3802 4408
intro 4409
dne 4410
intro 4411
= 25 168
imp 4413 89
all 4414
imp 4415 89
imp 186 108
imp 4416 4417
spec 124 193 4010
spec 4418 17 4419
spec 102 1 984
mp 102 4420 4421
mp 423 4422 984
mp 264 4412 4423
intro 4424
intro 4425
gen 4426
mp 3731 3801 4427
mp 3710 3718 4428
intro 4429
intro 4430
intro 4431
gen 4432
gen 4433
gen 4434
gen 4435
mp 664 3697 4436
intro 4437
+ 470 5
= 4439 364
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 616 4444
imp 4445 89
+ 470 17
= 4447 364
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 460 4452
imp 4453 89
= 665 1011
imp 4455 89
all 4456
imp 4457 89
* 1011 1
+ 4459 112
= 4460 512
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
+ 4459 5
= 4468 512
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 1015 4473
imp 4474 89
imp 4475 738
imp 4467 4476
* 1043 1
+ 4478 17
= 4479 519
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 3882 4484
imp 4485 89
+ 4478 5
= 4487 519
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 1047 4492
imp 4493 89
imp 4494 104
imp 4486 4495
all 4496
= 587 690
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 586 4502
imp 4503 89
= 289 690
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 287 4509
imp 4510 89
imp 4511 104
imp 4504 4512
all 4513
all 4514
spec 606 127 984
spec 4515 302 4516
spec 4497 5 4517
spec 4477 1 4518
imp 1024 4475
* 514 1
+ 4521 5
= 4522 519
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 518 4527
imp 4528 89
imp 528 4529
all 4530
= 690 318
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 307 4536
imp 4537 89
= 309 690
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 307 4543
imp 4544 89
imp 4538 4545
all 4546
all 4547
spec 611 127 984
spec 4548 112 4549
spec 4531 17 4550
spec 4520 5 4551
mp 469 4552 984
mp 4454 4519 4553
spec 4520 1 4551
mp 624 4555 984
mp 4446 4554 4556
intro 4557
intro 4558
gen 4559
gen 4560
gen 4561
gen 4562
gen 4563
mp 631 4438 4564
intro 4565
mp 307 984 984
intro 4567
intro 4568
mp 324 984 4569
intro 4570
dne 4571
mp 307 984 4572
mp 322 984 984
intro 4574
intro 4575
mp 324 984 4576
intro 4577
dne 4578
spec 4449 1 984
* 428 5
+ 4581 17
= 4582 1
subst 3038 127 318 984 3040
= 4582 42
= 470 461
spec 66 303 984
spec 4586 1 4587
refl 309
law 4589
subst 4585 308 317 4588 4590
subst 4583 318 127 4584 4591
mp 310 4580 4592
intro 4593
mp 4451 984 4594
intro 4595
gen 4596
mp 321 4579 4597
intro 4598
dne 4599
mp 313 4573 4600
intro 4601
intro 4602
gen 4603
gen 4604
gen 4605
gen 4606
mp 612 4566 4607
intro 4608
imp 573 89
all 4610
+ 568 17
= 569 4612
= 3025 3518
imp 4614 1807
spec 3031 17 3032
spec 4615 568 4616
* 563 17
+ 4618 127
= 4619 1
* 563 1
+ 4621 112
+ 4618 112
= 4622 4623
imp 264 738
imp 121 4625
spec 214 5 984
spec 4626 1 4627
= 665 563
imp 4629 89
all 4630
imp 4631 89
= 562 1539
imp 4633 89
all 4634
imp 4635 89
+ 3159 112
= 4637 512
+ 4621 127
= 4639 512
imp 4640 204
imp 4638 4641
imp 4636 4642
= 1534 1472
imp 4644 89
all 4645
imp 4646 89
+ 3318 127
= 4648 519
* 1539 1
+ 4650 364
= 4651 519
imp 4652 204
imp 4649 4653
imp 4647 4654
all 4655
= 1540 1578
imp 4657 89
all 4658
imp 4659 89
+ 3527 364
= 4661 690
* 1472 1
+ 4663 17
= 4664 690
imp 4665 204
imp 4662 4666
imp 4660 4667
all 4668
all 4669
= 562 1664
imp 4671 89
all 4672
imp 4673 89
* 1578 5
+ 4675 112
= 4676 866
* 1578 1
+ 4678 17
= 4679 866
imp 4680 204
imp 4677 4681
imp 4674 4682
all 4683
all 4684
all 4685
all 2960
spec 581 364 984
spec 4687 127 4688
spec 4686 17 4689
spec 4670 112 4690
spec 4656 1 4691
spec 4643 5 4692
mp 4632 4693 984
mp 573 4694 984
mp 570 4695 984
mp 108 4628 4696
= 1534 1539
imp 4698 89
all 4699
imp 4700 89
= 4619 512
= 4622 512
imp 4703 264
imp 4702 4704
imp 4701 4705
= 1540 1472
imp 4707 89
all 4708
imp 4709 89
+ 3318 364
= 4711 519
+ 4650 127
= 4713 519
imp 4714 204
imp 4712 4715
imp 4710 4716
all 4717
= 1629 1578
imp 4719 89
all 4720
imp 4721 89
+ 3527 512
= 4723 690
imp 4724 4666
imp 4722 4725
all 4726
all 4727
spec 4686 112 4689
spec 4728 17 4729
spec 4718 5 4730
spec 4706 1 4731
mp 567 4732 984
mp 570 4733 984
mp 573 4734 984
mp 204 4697 4735
subst 4194 5 1 4736 4196
subst 1147 1 5 4737 1235
refl 4612
law 4739
subst 4624 5 1 4738 4740
= 1 4637
refl 572
law 4743
subst 4742 572 364 984 4744
subst 1809 572 4612 4741 4745
subst 4620 364 4612 4746 984
mp 4613 4617 4747
mp 1471 984 4748
intro 4749
gen 4750
mp 4611 984 4751
intro 4752
dne 4753
mp 37 984 4754
intro 4755
gen 4756
mp 590 984 4757
intro 4758
dne 4759
intro 4760
mp 598 984 984
intro 4762
intro 4763
mp 600 984 4764
intro 4765
dne 4766
mp 598 4761 4767
intro 4768
mp 287 984 984
intro 4770
intro 4771
mp 600 984 4772
intro 4773
dne 4774
mp 287 4769 4775
intro 4776
mp 601 4777 984
intro 4778
mp 591 984 984
intro 4780
intro 4781
mp 593 984 4782
intro 4783
dne 4784
mp 591 4779 4785
intro 4786
mp 586 984 984
intro 4788
intro 4789
mp 593 984 4790
intro 4791
dne 4792
mp 586 4787 4793
intro 4794
mp 594 4795 984
intro 4796
intro 4797
gen 4798
gen 4799
gen 4800
gen 4801
mp 607 4609 4802
intro 4803
s 4619
+ 4805 1
= 4806 4619
imp 4807 89
all 4808
imp 4809 89
spec 181 569 984
+ 4637 1
= 4812 4619
imp 4813 89
all 4814
imp 4815 89
= 4806 4637
imp 4817 89
all 4818
imp 4819 89
* 1539 112
+ 4821 364
s 4822
+ 4823 1
* 1539 17
+ 4825 127
= 4824 4826
imp 4827 89
all 4828
imp 4829 89
+ 4826 1
= 4831 5
imp 4832 89
all 4833
imp 4834 89
= 4824 5
imp 4836 89
all 4837
imp 4838 89
imp 4835 4839
imp 4830 4840
* 1472 127
+ 4842 512
s 4843
+ 4844 1
= 4845 17
imp 4846 89
all 4847
imp 4848 89
= 4845 5
imp 4850 89
all 4851
imp 4852 89
imp 108 4853
imp 4849 4854
all 4855
s 569
spec 125 4857 984
spec 4856 572 4858
spec 4841 569 4859
+ 4618 563
+ 4861 1
= 4862 4637
imp 4863 89
all 4864
imp 4865 89
= 4806 4861
imp 4867 89
all 4868
imp 4869 89
+ 4821 1539
= 4824 4871
imp 4872 89
all 4873
imp 4874 89
+ 4871 1
= 4876 5
imp 4877 89
all 4878
imp 4879 89
imp 4880 4839
imp 4875 4881
+ 568 561
spec 4856 4883 4858
spec 4882 572 4884
+ 4618 561
+ 4886 1
= 4887 4861
imp 4888 89
all 4889
imp 4890 89
= 4806 4886
imp 4892 89
all 4893
imp 4894 89
+ 4821 563
= 4824 4896
imp 4897 89
all 4898
imp 4899 89
+ 4896 1
= 4901 5
imp 4902 89
all 4903
imp 4904 89
imp 4905 4839
imp 4900 4906
+ 568 283
spec 4856 4908 4858
spec 4907 4883 4909
= 4857 4908
= 4805 1
imp 4912 4839
spec 110 4857 984
spec 4913 4908 4914
= 1 4886
addS 568 112
law 4917
refl 4908
law 4919
subst 4916 4908 4857 4918 4920
mp 4911 4915 4921
mp 4895 4910 4922
+ 4618 1
= 4924 4618
imp 4925 89
all 4926
imp 4927 89
+ 4821 1
= 4929 4821
imp 4930 89
all 4931
imp 4932 89
+ 4821 5
= 4901 4934
imp 4935 89
all 4936
imp 4937 89
imp 3100 4938
imp 4933 4939
+ 4842 1
= 4941 4842
imp 4942 89
all 4943
imp 4944 89
+ 4842 17
+ 4946 1
+ 4842 5
= 4947 4948
imp 4949 89
all 4950
imp 4951 89
imp 108 4952
imp 4945 4953
all 4954
* 1578 364
+ 4956 1
= 4957 112
imp 4958 89
all 4959
imp 4960 89
+ 4956 17
+ 4962 1
= 4963 135
imp 4964 89
all 4965
imp 4966 89
imp 108 4967
imp 4961 4968
all 4969
all 4970
spec 144 568 984
spec 4971 568 4972
spec 4955 283 4973
spec 4940 561 4974
spec 92 568 984
mp 4928 4975 4976
mp 567 4977 984
mp 4891 4923 4978
mp 4870 4885 4979
+ 3159 1
= 4981 4637
imp 4982 89
all 4983
imp 4984 89
= 4862 3159
imp 4986 89
all 4987
imp 4988 89
= 4876 4825
imp 4990 89
all 4991
imp 4992 89
+ 4825 1
= 4994 5
imp 4995 89
all 4996
imp 4997 89
imp 4998 4880
imp 4993 4999
+ 4842 1472
+ 5001 1
= 5002 17
imp 5003 89
all 5004
imp 5005 89
= 5002 5
imp 5007 89
all 5008
imp 5009 89
imp 108 5010
imp 5006 5011
all 5012
spec 125 4883 984
spec 5013 571 5014
spec 5000 572 5015
* 563 168
+ 5017 1
= 5018 3159
imp 5019 89
all 5020
imp 5021 89
= 4862 5017
imp 5023 89
all 5024
imp 5025 89
* 1539 283
= 4876 5027
imp 5028 89
all 5029
imp 5030 89
+ 5027 1
= 5032 5
imp 5033 89
all 5034
imp 5035 89
imp 5036 4880
imp 5031 5037
* 561 6
spec 5013 5039 5014
spec 5038 571 5040
= 4883 5039
= 4861 1
imp 5043 4880
spec 110 4883 984
spec 5044 5039 5045
= 1 5017
mulS 561 5
law 5048
refl 5039
law 5050
subst 5047 5039 4883 5049 5051
mp 5042 5046 5052
mp 5026 5041 5053
= 1534 563
imp 5055 89
all 5056
imp 5057 89
= 1540 1539
imp 5059 89
all 5060
imp 5061 89
= 5032 3318
imp 5063 89
all 5064
imp 5065 89
imp 3072 5066
imp 5062 5067
= 1629 1472
imp 5069 89
all 5070
imp 5071 89
* 1472 17
+ 5073 1
= 5074 3527
imp 5075 89
all 5076
imp 5077 89
imp 108 5078
imp 5072 5079
all 5080
= 2031 112
imp 5082 89
all 5083
imp 5084 89
* 1578 17
+ 5086 1
= 5087 148
imp 5088 89
all 5089
imp 5090 89
imp 108 5091
imp 5085 5092
all 5093
all 5094
spec 157 561 984
spec 5095 561 5096
spec 5081 6 5097
spec 5068 1 5098
spec 92 561 984
mp 5058 5099 5100
mp 186 5101 984
mp 5022 5054 5102
mp 4989 5016 5103
= 572 572
spec 4983 17 984
mp 5105 5106 4744
intro 5107
mp 4985 5104 5108
mp 4866 4980 5109
mp 4820 4860 5110
= 572 569
= 4637 1
imp 5113 4835
spec 110 572 984
spec 5114 569 5115
= 1 4619
refl 569
law 5118
subst 5117 569 364 984 5119
subst 5113 364 569 5120 984
mp 5112 5116 5121
mp 4816 5111 5122
mp 4810 4811 5123
intro 5124
imp 204 89
spec 559 1 984
spec 558 5 5127
mp 5126 5128 984
mp 186 5125 5129
intro 5130
dne 5131
intro 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
gen 5138
gen 5139
gen 5140
mp 582 4804 5141
intro 5142
imp 1147 89
spec 210 1 984
spec 209 5 5145
imp 272 264
spec 206 5 984
spec 5147 1 5148
mp 200 5149 984
mp 204 5146 5150
imp 738 121
spec 110 5 984
spec 5152 1 5153
subst 1147 1 5 984 1235
mp 104 5154 5155
mp 108 984 5156
intro 5157
mp 5144 5151 5158
intro 5159
gen 5160
gen 5161
mp 560 5143 5162
intro 5163
+ 5 317
= 5165 127
spec 4005 317 984
* 5 428
+ 17 5168
= 5169 1
= 25 42
spec 15 5 984
spec 5171 317 5172
subst 5170 318 127 4584 5173
mp 5166 5167 5174
intro 5175
mp 4007 984 5176
intro 5177
gen 5178
mp 321 4579 5179
intro 5180
dne 5181
intro 5182
gen 5183
gen 5184
gen 5185
gen 5186
mp 557 5164 5187
intro 5188
s 2984
* 5190 1
* 1011 17
s 5192
= 5191 5193
imp 5194 89
all 5195
imp 5196 89
imp 756 5197
all 5198
imp 5199 89
all 5200
imp 204 368
imp 229 5202
all 5203
* 6 512
s 5205
* 5206 1
* 848 17
s 5208
= 5207 5209
imp 5210 89
all 5211
imp 5212 89
imp 423 5213
all 5214
imp 5215 89
all 5216
imp 5217 89
imp 5204 5218
imp 359 5219
spec 442 17 984
spec 5220 5 5221
mp 493 5222 984
mp 500 5223 984
+ 1016 112
= 5 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 4458 5230
imp 5231 89
imp 699 3464
imp 683 5233
all 5234
all 5235
imp 5236 89
imp 5232 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
s 4581
* 427 364
+ 5244 17
* 5243 5245
+ 364 5246
= 5247 462
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 460 5252
imp 5253 89
* 1043 112
s 5255
* 1042 519
+ 5257 127
* 5256 5258
+ 519 5259
= 5260 521
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 518 5265
imp 5266 89
imp 528 5267
imp 511 5268
all 5269
all 5270
imp 5271 89
imp 5254 5272
imp 5273 89
s 308
* 302 127
+ 5276 5
* 5275 5277
+ 127 5278
spec 5240 5279 984
= 25 427
imp 5281 89
all 5282
imp 5283 89
imp 121 4169
spec 175 5 984
spec 5285 302 5286
= 128 427
imp 5288 89
all 5289
imp 5290 89
= 25 127
imp 5292 89
all 5293
imp 5294 89
imp 3215 121
imp 2894 5296
= 128 17
imp 5298 89
all 5299
imp 5300 89
imp 108 635
imp 5301 5302
all 5303
spec 125 5 984
spec 5304 112 5305
spec 5297 302 5306
mp 5295 5307 984
+ 832 1
= 5309 427
imp 5310 89
all 5311
imp 5312 89
= 128 832
imp 5314 89
all 5315
imp 5316 89
* 51 364
= 2895 5318
imp 5319 89
all 5320
imp 5321 89
+ 5318 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
imp 5327 3215
imp 5322 5328
= 2900 17
imp 5330 89
all 5331
imp 5332 89
imp 108 2904
imp 5333 5334
all 5335
* 51 112
spec 125 112 984
spec 5336 5337 5338
spec 5329 302 5339
= 112 5337
imp 1981 3215
spec 110 112 984
spec 5342 5337 5343
= 1 832
spec 56 112 984
refl 5337
law 5347
subst 5345 5337 112 5346 5348
mp 5341 5344 5349
mp 5317 5340 5350
= 128 127
imp 5352 89
all 5353
imp 5354 89
= 5323 568
imp 5356 89
all 5357
imp 5358 89
imp 3215 5359
imp 2851 5360
= 216 563
imp 5362 89
all 5363
imp 5364 89
* 51 17
+ 5366 1
= 5367 3159
imp 5368 89
all 5369
imp 5370 89
imp 108 5371
imp 5365 5372
all 5373
= 5367 148
imp 5375 89
all 5376
imp 5377 89
imp 108 5378
imp 493 5379
all 5380
all 5381
spec 157 51 984
spec 5382 168 5383
spec 5374 112 5384
spec 5361 112 5385
spec 220 17 984
mp 2847 5386 5387
spec 92 112 984
mp 5355 5388 5389
mp 5313 5351 5390
mp 5291 5308 5391
mp 5284 5287 5392
mp 460 984 5393
* 1 5277
+ 5395 127
* 5396 303
+ 5397 5
= 5279 5398
spec 5249 5396 984
s 470
* 5401 5245
+ 364 5402
* 1 5245
+ 5404 364
* 5405 428
+ 5406 17
= 5403 5407
s 4459
* 1010 512
+ 5410 5
* 5409 5411
+ 512 5412
* 1 5411
+ 5414 512
* 5415 1011
+ 5416 5
= 5413 5417
all 5418
s 4478
* 1042 17
+ 5421 5
* 5420 5422
+ 17 5423
* 1 5422
+ 5425 17
* 5426 1043
+ 5427 5
= 5424 5428
all 5429
all 5430
spec 455 302 984
spec 5431 127 5432
spec 5419 5 5433
spec 5408 1 5434
mp 5399 5400 5435
intro 5436
mp 5251 5394 5437
intro 5438
mp 5254 984 5439
= 4521 5259
imp 5441 89
all 5442
imp 5443 89
= 690 3929
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 3928 5449
imp 5450 89
* 884 1
= 5452 5
imp 5453 89
all 5454
imp 5455 89
+ 690 5
= 5457 3929
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 3928 5462
imp 5463 89
imp 5456 5464
imp 5451 5465
+ 5410 112
* 5193 5467
* 561 690
s 5469
= 169 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 17
= 866 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
* 5470 1
= 5484 5
imp 5485 89
all 5486
imp 5487 89
+ 866 5
= 5489 5476
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5474 5494
imp 5495 89
imp 5488 5496
imp 5483 5497
all 5498
* 868 1
= 5500 5
imp 5501 89
all 5502
imp 5503 89
+ 873 5
= 5505 875
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 872 5510
imp 5511 89
imp 5504 5512
imp 882 5513
all 5514
all 5515
+ 919 5
= 5517 462
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 460 5522
imp 5523 89
imp 474 5524
imp 1214 5525
all 5526
all 5527
all 5528
spec 488 512 984
spec 5529 364 5530
spec 5516 5 5531
spec 5499 1 5532
spec 5466 5468 5533
mp 528 5534 984
= 4521 5256
imp 5536 89
all 5537
imp 5538 89
* 1539 519
s 5540
* 5541 127
s 5542
= 5452 5543
imp 5544 89
all 5545
imp 5546 89
* 5543 5
= 5452 5548
imp 5549 89
all 5550
imp 5551 89
imp 5547 5552
= 5484 17
imp 5554 89
all 5555
imp 5556 89
= 5484 69
imp 5558 89
all 5559
imp 5560 89
imp 5557 5561
all 5562
spec 249 5190 984
spec 5563 5193 5564
spec 5553 5467 5565
* 6 519
s 5567
* 5568 1
= 5569 5543
imp 5570 89
all 5571
imp 5572 89
imp 2329 5573
spec 5574 5 984
mp 511 5575 984
mp 5539 5566 5576
mp 5444 5535 5577
intro 5578
intro 5579
gen 5580
gen 5581
mp 5271 5440 5582
intro 5583
mp 5274 5280 5584
intro 5585
mp 5242 984 5586
intro 5587
gen 5588
mp 5201 5224 5589
intro 5590
dne 5591
intro 5592
intro 5593
intro 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 552 5189 5599
intro 5600
mp 460 984 984
intro 5602
intro 5603
mp 468 984 5604
intro 5605
dne 5606
mp 460 984 5607
mp 466 984 984
intro 5609
intro 5610
mp 468 984 5611
intro 5612
dne 5613
+ 512 17
= 5615 5225
imp 5616 89
all 5617
imp 5618 89
= 4459 17
imp 5620 89
all 5621
+ 519 112
+ 1048 127
= 5623 5624
imp 5625 89
all 5626
imp 5627 89
* 8 1011
+ 5629 112
= 5615 5630
spec 5626 8 984
* 18 1043
+ 5633 127
= 3518 5634
* 5 1011
+ 5636 112
= 1 519
refl 512
law 5639
subst 5638 512 5637 984 5640
* 17 1043
+ 5642 127
+ 5643 1
= 5644 5634
* 1043 5
= 1 5646
refl 4459
law 5648
subst 5647 4459 17 984 5649
subst 2584 17 4459 5650 2586
+ 5643 5646
= 5652 1
* 127 364
* 1 5654
* 5 5654
* 5 364
+ 5657 112
+ 5656 5658
+ 5 5659
+ 3101 5660
+ 5655 5661
+ 1 5662
= 1 5634
= 5634 1
+ 5656 5657
+ 5 5666
+ 3101 5667
+ 5655 5668
+ 1 5669
+ 5670 112
* 364 512
* 5 5672
* 5 512
* 17 5672
* 17 512
+ 5675 5676
+ 17 5677
+ 5674 5678
+ 5673 5679
+ 5 5680
+ 5681 127
= 5682 1
+ 5669 112
+ 1 5684
+ 5680 127
+ 5 5686
= 5687 8
= 5686 1
+ 5668 112
+ 5655 5690
+ 5679 127
+ 5673 5692
+ 5673 1
= 5693 5694
= 5692 1
+ 5667 112
+ 3101 5697
+ 5678 127
+ 5674 5699
+ 5674 1
= 5700 5701
= 5699 1
+ 5666 112
+ 5 5704
+ 5677 127
+ 17 5706
= 5707 25
+ 5677 1
+ 5676 1
+ 5675 5710
= 5709 5711
* 512 519
* 112 5713
+ 5714 5
+ 5715 1
+ 5714 8
= 5716 5717
all 5718
spec 23 5656 984
spec 5719 5657 5720
spec 5712 112 5721
refl 5705
law 5723
subst 5708 5704 5659 5722 5724
+ 5678 1
+ 17 5709
= 5726 5727
+ 112 8
= 159 5729
all 5730
spec 23 5 984
spec 5731 5666 5732
spec 5728 112 5733
subst 5703 5705 5660 5725 5734
refl 5698
law 5736
subst 5702 5697 5660 5735 5737
+ 5679 1
+ 5674 5726
= 5739 5740
* 17 519
+ 5742 5
+ 5743 1
+ 5742 8
= 5744 5745
all 5746
spec 23 3101 984
spec 5747 5667 5748
spec 5741 112 5749
subst 5696 5698 5661 5738 5750
refl 5691
law 5752
subst 5695 5690 5661 5751 5753
+ 5680 1
+ 5673 5739
= 5755 5756
* 17 5713
+ 5758 5
+ 5759 1
+ 5758 8
= 5760 5761
all 5762
spec 23 5655 984
spec 5763 5668 5764
spec 5757 112 5765
subst 5689 5691 5662 5754 5766
refl 5685
law 5768
subst 5688 5684 5662 5767 5769
+ 5681 1
+ 5 5755
= 5771 5772
spec 23 1 984
spec 22 5669 5774
spec 5773 112 5775
subst 5683 5685 5663 5770 5776
= 5634 3025
= 5633 1
+ 5654 364
+ 51 5780
* 13 5781
+ 5 17
+ 5672 512
+ 51 5784
* 5783 5785
= 5786 1
+ 5655 3101
+ 1 5788
+ 5789 5667
+ 5673 5674
+ 5 5791
+ 5792 5678
= 5793 1
+ 5788 5667
+ 1 5795
+ 5791 5678
+ 5 5797
= 5798 8
+ 5791 1
+ 5673 5701
= 5800 5801
spec 5763 3101 5764
spec 5802 5667 5803
refl 5796
law 5805
subst 5799 5795 5669 5804 5806
+ 5792 1
+ 5 5800
= 5808 5809
spec 22 5788 5774
spec 5810 5667 5811
subst 5794 5796 5670 5807 5812
* 1 5781
* 5 5781
+ 5814 5815
* 5 5785
* 17 5785
+ 5817 5818
= 5819 1
+ 5789 5815
+ 5792 5818
= 5822 5808
= 5818 1
* 5 51
* 5 5780
+ 5825 5826
* 17 51
* 17 5784
+ 5828 5829
= 5830 1
+ 5 5826
+ 17 5829
= 5833 25
+ 5672 1
* 17 5835
+ 5675 70
= 5836 5837
* 112 8
+ 148 238
= 5839 5840
all 5841
spec 74 5 984
spec 5842 5654 5843
spec 5838 364 5844
refl 5832
law 5846
subst 5834 5826 5666 5845 5847
+ 1 5829
= 5830 5849
spec 53 5 984
refl 5827
law 5852
subst 5850 5825 5 5851 5853
subst 5831 5832 5667 5848 5854
* 17 216
+ 5828 70
= 5856 5857
spec 5842 51 5843
spec 5858 5780 5859
subst 5824 5827 5667 5855 5860
refl 5821
law 5862
subst 5823 5815 5667 5861 5863
+ 1 5818
= 5819 5865
= 5817 1
* 1 5780
+ 52 5868
* 5 5784
+ 5825 5870
= 5871 1
+ 1 5868
+ 5 5870
= 5874 8
* 5 5835
+ 5673 59
= 5876 5877
spec 74 1 984
spec 73 5654 5879
spec 5878 364 5880
refl 5873
law 5882
subst 5875 5868 5788 5881 5883
+ 1 5870
= 5871 5885
spec 53 1 984
refl 5869
law 5888
subst 5886 52 1 5887 5889
subst 5872 5873 5789 5884 5890
* 5 216
+ 5825 59
= 5892 5893
spec 73 51 5879
spec 5894 5780 5895
subst 5867 5869 5789 5891 5896
refl 5816
law 5898
subst 5866 5814 5789 5897 5899
subst 5820 5821 5790 5864 5900
* 5783 1
+ 59 70
= 5902 5903
spec 80 1 984
spec 79 5 5905
spec 5904 5781 5906
subst 5787 5816 5790 5901 5907
subst 5787 5790 5670 5813 5908
* 13 1011
* 5783 1043
= 5911 5902
= 1043 1
+ 5780 51
+ 5784 51
= 5915 1
+ 51 364
+ 5654 5917
+ 5672 216
+ 51 5835
= 5919 5920
+ 5713 8
+ 5713 1
+ 5 5923
= 5922 5924
all 5925
spec 34 5654 984
spec 5926 51 5927
spec 5921 364 5928
+ 364 51
+ 5654 5930
+ 512 51
+ 5672 5932
= 5933 5835
+ 1 512
= 2900 5935
spec 15 364 984
spec 5936 51 5937
refl 5931
law 5939
subst 5934 5930 5917 5938 5940
+ 5784 1
+ 5672 2900
= 5942 5943
+ 5713 5
+ 5945 1
= 5946 5922
all 5947
spec 23 5654 984
spec 5948 364 5949
spec 5944 51 5950
subst 5916 5931 5918 5941 5951
subst 5916 5918 5781 5929 5952
s 5780
= 1 5915
+ 5780 0
s 5956
+ 5784 0
s 5958
= 5959 193
add0 5780
law 5961
refl 5957
law 5963
subst 5960 5956 5780 5962 5964
addS 5780 0
law 5966
subst 5916 5957 5954 5965 5967
refl 5914
law 5969
subst 5955 5914 5954 5968 5970
= 1043 193
= 1042 1
+ 51 127
* 5974 364
* 5917 512
= 5976 1
+ 364 5654
spec 5936 5654 5937
+ 5318 5654
+ 817 5672
+ 1 5672
= 5981 5982
spec 56 364 984
refl 5980
law 5985
subst 5983 5318 364 5984 5986
* 5917 1
* 364 1
+ 55 5989
= 5988 5990
+ 51 5
* 5992 1
+ 55 59
= 5993 5994
all 5995
spec 80 51 984
spec 5996 127 5997
spec 5991 364 5998
subst 5977 5980 5978 5987 5999
subst 5977 5978 5780 5979 6000
* 1 512
= 1042 6002
= 563 1
+ 127 51
= 2895 3028
spec 15 127 984
spec 6006 51 6007
= 1 5930
= 5930 1
+ 127 0
s 6011
+ 364 0
s 6013
= 6014 193
add0 127
law 6016
refl 6012
law 6018
subst 6015 6011 127 6017 6019
addS 127 0
law 6021
subst 6010 6012 561 6020 6022
refl 6005
law 6024
subst 6009 6005 561 6023 6025
subst 6004 6005 5974 6008 6026
refl 1010
law 6028
subst 6003 561 5974 6027 6029
subst 5973 5975 5780 6001 6030
refl 1011
law 6032
subst 5972 1010 5780 6031 6033
subst 5913 5954 5914 5971 6034
subst 5913 5914 5781 5953 6035
refl 5910
law 6037
subst 5912 1011 5781 6036 6038
= 5633 1048
spec 5171 1 5172
refl 5629
law 6042
subst 6040 8 13 6041 6043
subst 5779 5910 5782 6039 6044
subst 5779 5782 5670 5909 6045
refl 5630
law 6047
subst 5778 5629 5670 6046 6048
subst 5665 5671 5663 5777 6049
subst 5664 5630 5663 6050 6048
+ 5660 5789
+ 5676 127
+ 5675 6053
+ 17 6054
+ 6055 5792
= 6056 1
+ 3101 5659
+ 5655 6058
+ 1 6059
+ 5 6060
+ 5674 6054
+ 5673 6062
+ 5 6063
+ 17 6064
= 6065 1
+ 5 6059
+ 1 6067
+ 17 6063
+ 5 6069
= 6070 8
= 6069 1
+ 5 6058
+ 5655 6073
+ 17 6062
+ 5673 6075
= 6076 5694
+ 17 5701
+ 5674 25
= 6078 6079
+ 5 113
= 5729 6081
all 6082
spec 34 5 984
spec 6083 3101 6084
spec 6080 5659 6085
refl 6074
law 6087
subst 6077 6073 5661 6086 6088
+ 17 5694
+ 5673 25
= 6090 6091
spec 6083 5655 6084
spec 6092 6058 6093
subst 6072 6074 5662 6089 6094
refl 6068
law 6096
subst 6071 6067 5662 6095 6097
spec 6083 1 6084
spec 32 6059 6099
subst 6066 6068 5663 6098 6100
+ 5659 5789
+ 5 6102
+ 6054 5792
+ 17 6104
= 6105 25
= 6104 1
+ 3101 5658
+ 5655 6108
+ 1 6109
+ 5656 6110
+ 5674 6053
+ 5673 6112
+ 5 6113
+ 5675 6114
= 6115 1
+ 5656 6109
+ 1 6117
+ 5675 6113
+ 5 6119
= 6120 8
= 6119 1
+ 5656 6108
+ 5655 6123
+ 5675 6112
+ 5673 6125
= 6126 5694
+ 5675 5701
+ 5675 1
+ 5674 6129
= 6128 6130
+ 5714 1
+ 5 6132
= 5717 6133
all 6134
spec 34 5656 984
spec 6135 3101 6136
spec 6131 5658 6137
refl 6124
law 6139
subst 6127 6123 6058 6138 6140
+ 5675 5694
+ 5673 6129
= 6142 6143
spec 6135 5655 6136
spec 6144 6108 6145
subst 6122 6124 6059 6141 6146
refl 6118
law 6148
subst 6121 6117 6059 6147 6149
+ 5675 8
+ 5 6129
= 6151 6152
spec 6135 1 6136
spec 6153 6109 6154
subst 6116 6118 6060 6150 6155
+ 5658 5789
+ 5656 6157
+ 6053 5792
+ 5675 6159
= 6160 6129
= 6159 1
+ 3101 112
+ 5655 6163
+ 1 6164
+ 5657 6165
+ 5674 127
+ 5673 6167
+ 5 6168
+ 5676 6169
= 6170 1
+ 5657 6164
+ 1 6172
+ 5676 6168
+ 5 6174
= 6175 8
= 6174 1
+ 5657 6163
+ 5655 6178
+ 5676 6167
+ 5673 6180
= 6181 5694
+ 5676 5701
+ 5674 5710
= 6183 6184
* 112 519
+ 6186 8
+ 6186 1
+ 5 6188
= 6187 6189
all 6190
spec 34 5657 984
spec 6191 3101 6192
spec 6185 112 6193
refl 6179
law 6195
subst 6182 6178 6108 6194 6196
+ 5676 5694
+ 5673 5710
= 6198 6199
spec 6191 5655 6192
spec 6200 6163 6201
subst 6177 6179 6109 6197 6202
refl 6173
law 6204
subst 6176 6172 6109 6203 6205
+ 5676 8
+ 5 5710
= 6207 6208
spec 6191 1 6192
spec 6209 6164 6210
subst 6171 6173 6110 6206 6211
+ 112 5789
+ 5657 6213
+ 127 5792
+ 5676 6215
= 6216 5710
= 6215 1
+ 112 5788
+ 1 6219
+ 127 5791
+ 5 6221
= 6222 8
= 6221 1
+ 112 3101
+ 5655 6225
+ 127 5674
+ 5673 6227
= 6228 5694
= 128 3025
spec 15 112 984
spec 6230 3101 6231
refl 6226
law 6233
subst 6229 6225 6163 6232 6234
+ 127 5694
+ 5673 128
= 6236 6237
+ 364 8
+ 5 2895
= 6239 6240
all 6241
spec 34 112 984
spec 6242 5655 6243
spec 6238 3101 6244
subst 6224 6226 6164 6235 6245
refl 6220
law 6247
subst 6223 6219 6164 6246 6248
+ 127 8
+ 5 128
= 6250 6251
spec 6242 1 6243
spec 6252 5788 6253
subst 6218 6220 6165 6249 6254
refl 6214
law 6256
subst 6217 6213 6165 6255 6257
+ 6053 1
+ 5676 128
= 6259 6260
+ 6186 5
+ 6262 1
= 6263 6187
all 6264
spec 23 5657 984
spec 6265 112 6266
spec 6261 5789 6267
subst 6162 6214 6166 6258 6268
subst 6162 6166 6110 6212 6269
refl 6158
law 6271
subst 6161 6157 6110 6270 6272
+ 6054 1
+ 5675 6259
= 6274 6275
spec 5719 5658 5720
spec 6276 5789 6277
subst 6107 6158 6111 6273 6278
subst 6107 6111 6060 6156 6279
refl 6103
law 6281
subst 6106 6102 6060 6280 6282
+ 6055 1
+ 17 6274
= 6284 6285
spec 5731 5659 5732
spec 6286 5789 6287
subst 6057 6103 6061 6283 6288
subst 6057 6061 5663 6101 6289
+ 5660 4459
+ 6055 5646
= 6292 6284
= 5646 1
* 5781 1
* 5785 5
= 6296 1
* 5780 1
+ 55 6298
* 51 5
* 5784 5
+ 6300 6301
= 6302 1
+ 1 6298
+ 5 6301
= 6305 8
= 6301 1
* 5654 1
+ 6308 5989
* 5672 5
+ 6310 2383
= 6311 1
+ 5655 5989
+ 5673 2383
= 6314 5694
* 512 1
= 6316 6002
spec 66 364 984
spec 6317 1 6318
refl 6313
law 6320
subst 6315 5989 3101 6319 6321
+ 1 2383
= 6311 6323
= 6310 1
* 127 3101
* 364 5674
= 6327 1
* 2488 364
* 5657 1
* 5 5989
= 6330 6331
spec 86 1 984
spec 85 127 6333
spec 6332 364 6334
* 1897 364
* 2344 512
= 6337 6002
= 5989 3101
spec 66 127 984
spec 6339 1 6340
refl 6336
law 6342
subst 6338 1897 2488 6341 6343
= 1 6337
* 2344 1
* 364 59
= 6346 6347
* 2383 1
* 512 59
= 6349 6350
all 6351
spec 86 127 984
spec 6352 1 6353
spec 6348 364 6354
subst 6345 6336 6326 6355 6343
subst 6328 6336 6329 6344 6356
subst 6328 6329 5655 6335 6357
* 127 5989
* 364 2383
= 6360 5989
refl 6359
law 6362
subst 6361 5989 3101 6319 6363
* 5672 1
* 364 6316
= 6365 6366
spec 6352 364 6353
spec 6367 1 6368
subst 6325 6359 6326 6364 6369
subst 6325 6326 5655 6358 6370
refl 6309
law 6372
subst 6324 6308 5655 6371 6373
subst 6312 6313 5788 6322 6374
* 5784 1
+ 6365 6316
= 6376 6377
* 5945 1
* 5713 1
+ 6380 59
= 6379 6381
all 6382
spec 80 5654 984
spec 6383 364 6384
spec 6378 1 6385
subst 6307 6309 5788 6375 6386
refl 6304
law 6388
subst 6306 6298 5788 6387 6389
+ 1 6301
= 6302 6391
spec 56 1 984
refl 6299
law 6394
subst 6392 55 1 6393 6395
subst 6303 6304 5789 6390 6396
* 5785 1
+ 55 6376
= 6398 6399
spec 5996 5780 5997
spec 6400 1 6401
subst 6297 6299 5789 6397 6402
= 5646 64
subst 6404 1011 5781 6036 5649
subst 6294 6295 5789 6403 6405
refl 6291
law 6407
subst 6293 4459 5789 6406 6408
+ 1 5646
= 5652 6410
= 5643 1
= 5643 3025
= 5642 1
= 5642 70
refl 5636
law 6416
subst 6415 1011 5781 6036 6417
subst 6414 5815 5667 5861 6418
refl 5637
law 6420
subst 6413 5636 5667 6419 6421
subst 6412 5697 5660 5735 6422
+ 5637 4459
refl 6424
law 6425
subst 6411 5637 5660 6423 6426
subst 5653 6291 6052 6409 6427
subst 5653 6052 5663 6290 6428
subst 5653 5663 5630 6051 6429
subst 5645 4459 17 5651 6430
subst 5635 5637 512 5641 6431
mp 5631 5632 6432
intro 6433
mp 5628 984 6434
intro 6435
gen 6436
mp 5622 984 6437
intro 6438
dne 6439
mp 5619 984 6440
intro 6441
gen 6442
mp 465 5614 6443
intro 6444
dne 6445
mp 479 5608 6446
intro 6447
intro 6448
intro 6449
gen 6450
gen 6451
gen 6452
gen 6453
gen 6454
mp 489 5601 6455
intro 6456
* 666 722
+ 112 6458
= 6459 1
* 1 1810
* 1 899
* 112 112
* 17 6463
* 1 6464
+ 17 899
+ 5 6466
+ 6465 6467
+ 6462 6468
+ 6461 6469
+ 64 6470
* 5 722
+ 6472 112
* 6473 561
+ 6474 17
= 1 6475
= 6475 1
+ 6465 6466
+ 6462 6478
+ 6461 6479
+ 64 6480
+ 6481 5
* 5 915
* 112 127
* 5 6484
* 127 127
* 112 6486
* 5 6487
+ 112 6484
+ 6488 6489
+ 6485 6490
+ 6483 6491
+ 1812 6492
+ 6493 17
= 6494 1
+ 6480 5
+ 64 6496
+ 6492 17
+ 1812 6498
+ 1812 1
= 6499 6500
= 6498 1
+ 6479 5
+ 6461 6503
+ 6491 17
+ 6483 6505
+ 6483 1
= 6506 6507
= 6505 1
+ 6478 5
+ 6462 6510
+ 6490 17
+ 6485 6512
+ 6485 1
= 6513 6514
= 6512 1
+ 6466 5
+ 6465 6517
+ 6489 17
+ 6488 6519
+ 6488 1
= 6520 6521
= 6519 1
+ 5 899
+ 17 6524
+ 112 25
+ 17 113
= 6526 6527
all 6252
spec 34 17 984
spec 6529 5 6530
spec 6528 899 6531
+ 899 5
+ 17 6533
+ 6484 17
+ 112 6535
= 6536 113
+ 6484 1
+ 1 6484
= 6538 6539
spec 15 899 984
spec 6540 5 6541
refl 6534
law 6543
subst 6537 6533 6524 6542 6544
+ 6489 1
+ 112 6538
= 6546 6547
+ 3305 1
= 6549 6250
all 6550
spec 23 17 984
spec 6551 899 6552
spec 6548 5 6553
subst 6523 6534 6525 6545 6554
subst 6523 6525 6467 6532 6555
refl 6518
law 6557
subst 6522 6517 6467 6556 6558
+ 6490 1
+ 6488 6546
= 6560 6561
* 364 364
* 127 6563
* 17 6564
+ 6565 5
+ 6566 1
+ 6565 8
= 6567 6568
all 6569
spec 23 6465 984
spec 6570 6466 6571
spec 6562 5 6572
subst 6516 6518 6468 6559 6573
refl 6511
law 6575
subst 6515 6510 6468 6574 6576
+ 6491 1
+ 6485 6560
= 6578 6579
* 17 5654
+ 6581 5
+ 6582 1
+ 6581 8
= 6583 6584
all 6585
spec 23 6462 984
spec 6586 6478 6587
spec 6580 5 6588
subst 6509 6511 6469 6577 6589
refl 6504
law 6591
subst 6508 6503 6469 6590 6592
+ 6492 1
+ 6483 6578
= 6594 6595
* 112 364
* 17 6597
+ 6598 5
+ 6599 1
+ 6598 8
= 6600 6601
all 6602
spec 23 6461 984
spec 6603 6479 6604
spec 6596 5 6605
subst 6502 6504 6470 6593 6606
refl 6497
law 6608
subst 6501 6496 6470 6607 6609
+ 6493 1
+ 1812 6594
= 6611 6612
+ 6533 1
+ 899 8
= 6614 6615
all 6616
spec 23 64 984
spec 6617 6480 6618
spec 6613 5 6619
subst 6495 6497 6471 6610 6620
= 6475 42
= 6474 1
+ 6462 17
+ 64 6624
+ 51 112
* 6625 6626
+ 6485 112
+ 1812 6628
* 6629 5974
= 6630 1
+ 64 6461
+ 6632 6479
+ 1812 6483
+ 6634 1
+ 1812 6507
= 6635 6636
spec 6617 6461 6618
spec 6637 6479 6638
* 64 6626
* 6624 6626
+ 6640 6641
* 1812 5974
* 6628 5974
+ 6643 6644
= 6645 1
+ 6632 6641
+ 6634 6644
= 6648 6635
= 6644 1
+ 6462 6465
+ 6651 6466
+ 6485 6488
+ 6653 1
+ 6485 6521
= 6654 6655
spec 6586 6465 6587
spec 6656 6466 6657
* 6462 6626
* 17 6626
+ 6659 6660
* 6485 5974
* 112 5974
+ 6662 6663
= 6664 1
+ 6651 6660
+ 6653 6663
= 6667 6654
= 6663 1
+ 5828 899
* 112 51
+ 6671 6484
= 6672 6539
spec 53 17 984
refl 6670
law 6675
subst 6673 5828 17 6674 6676
* 112 216
+ 6671 238
= 6678 6679
* 127 8
+ 731 1897
= 6681 6682
all 6683
spec 74 17 984
spec 6684 51 6685
spec 6680 112 6686
subst 6669 6670 6466 6677 6687
refl 6666
law 6689
subst 6668 6660 6466 6688 6690
+ 1 6663
= 6664 6692
= 6662 1
* 6462 51
* 6462 112
+ 6695 6696
* 6485 51
* 6485 127
+ 6698 6699
= 6700 1
+ 6462 6696
+ 6485 6699
= 6703 6514
= 6699 1
* 899 112
* 1 6706
* 6484 127
* 5 6708
= 6709 59
* 6484 1
* 112 1897
= 6711 6712
* 731 1
* 127 59
= 6714 6715
all 6716
spec 86 17 984
spec 6717 112 6718
spec 6713 112 6719
refl 6707
law 6721
subst 6710 6706 6464 6720 6722
* 6485 1
* 5 6711
= 6724 6725
spec 85 899 6333
spec 6726 112 6727
subst 6705 6707 6465 6723 6728
refl 6702
law 6730
subst 6704 6696 6465 6729 6731
+ 1 6699
= 6700 6733
spec 53 6462 984
refl 6697
law 6736
subst 6734 6695 6462 6735 6737
subst 6701 6702 6651 6732 6738
* 6485 216
+ 6698 6724
= 6740 6741
* 6581 8
* 6581 5
* 6581 1
+ 6744 6745
= 6743 6746
all 6747
spec 74 6462 984
spec 6748 51 6749
spec 6742 112 6750
subst 6694 6697 6651 6739 6751
refl 6661
law 6753
subst 6693 6659 6651 6752 6754
subst 6665 6666 6652 6691 6755
* 6628 1
+ 6724 238
= 6757 6758
* 6582 1
+ 6745 59
= 6760 6761
all 6762
spec 80 6462 984
spec 6763 17 6764
spec 6759 6626 6765
subst 6650 6661 6652 6756 6766
subst 6650 6652 6479 6658 6767
refl 6647
law 6769
subst 6649 6641 6479 6768 6770
+ 1 6644
= 6645 6772
= 6643 1
* 64 51
* 64 112
+ 6775 6776
* 1812 51
* 1812 127
+ 6778 6779
= 6780 1
+ 64 6776
+ 1812 6779
= 6783 6500
* 1812 1
* 5 70
= 6785 6786
spec 85 5 6333
spec 6787 112 6788
refl 6782
law 6790
subst 6784 6776 6461 6789 6791
+ 1 6779
= 6780 6793
spec 53 64 984
refl 6777
law 6796
subst 6794 6775 64 6795 6797
subst 6781 6782 6632 6792 6798
* 1812 216
+ 6778 6785
= 6800 6801
* 899 8
* 899 5
* 899 1
+ 6804 6805
= 6803 6806
all 6807
spec 74 64 984
spec 6808 51 6809
spec 6802 112 6810
subst 6774 6777 6632 6799 6811
refl 6642
law 6813
subst 6773 6640 6632 6812 6814
subst 6646 6647 6633 6771 6815
* 6629 1
+ 6785 6757
= 6817 6818
* 6533 1
+ 6805 59
= 6820 6821
all 6822
spec 80 64 984
spec 6823 6624 6824
spec 6819 6626 6825
subst 6631 6642 6633 6816 6826
subst 6631 6633 6481 6639 6827
* 6625 283
* 6629 561
= 6830 6817
= 561 1
+ 112 51
spec 6230 51 6231
= 1 6005
= 6005 1
+ 112 0
s 6837
= 6012 193
add0 112
law 6840
refl 6838
law 6842
subst 6839 6837 112 6841 6843
addS 112 0
law 6845
subst 6836 6838 283 6844 6846
refl 6833
law 6848
subst 6835 6833 283 6847 6849
subst 6832 6833 6626 6834 6850
refl 6829
law 6852
subst 6831 283 6626 6851 6853
* 1 561
= 6474 6855
= 6473 1
+ 64 6462
+ 6858 17
+ 1812 6485
+ 6860 1
+ 1812 6514
= 6861 6862
spec 6617 6462 6618
spec 6863 17 6864
= 6473 3518
= 6472 1
* 1 6524
* 5 25
+ 1812 59
= 6869 6870
spec 73 5 5879
spec 6871 899 6872
= 6472 59
= 722 1
= 722 42
spec 2489 17 2490
refl 445
law 6878
subst 6876 348 899 6877 6879
subst 6875 6533 6524 6542 6880
refl 448
law 6882
subst 6874 445 6524 6881 6883
subst 6867 6868 6858 6873 6884
refl 449
law 6886
subst 6866 448 6858 6885 6887
subst 6857 6859 6625 6865 6888
refl 450
law 6890
subst 6856 449 6625 6889 6891
subst 6623 6829 6627 6854 6892
subst 6623 6627 6481 6828 6893
refl 451
law 6895
subst 6622 450 6481 6894 6896
subst 6477 6482 6471 6621 6897
subst 6476 451 6471 6898 6896
+ 6465 6524
+ 6462 6900
+ 6461 6901
+ 64 6902
+ 17 6903
+ 17 6484
+ 6488 6905
+ 6485 6906
+ 6483 6907
+ 1812 6908
+ 112 6909
= 6910 1
+ 17 6902
+ 64 6912
+ 112 6908
+ 1812 6914
= 6915 6500
= 6914 1
+ 17 6901
+ 6461 6918
+ 112 6907
+ 6483 6920
= 6921 6507
= 6920 1
+ 17 6900
+ 6462 6924
+ 112 6906
+ 6485 6926
= 6927 6514
= 6926 1
+ 6465 6525
+ 112 6905
+ 6488 6931
= 6932 6521
refl 6930
law 6934
subst 6933 6525 6467 6532 6935
+ 112 6521
+ 6488 113
= 6937 6938
spec 6529 6465 6530
spec 6939 6524 6940
subst 6929 6930 6468 6936 6941
refl 6925
law 6943
subst 6928 6924 6468 6942 6944
+ 112 6514
+ 6485 113
= 6946 6947
spec 6529 6462 6530
spec 6948 6900 6949
subst 6923 6925 6469 6945 6950
refl 6919
law 6952
subst 6922 6918 6469 6951 6953
+ 112 6507
+ 6483 113
= 6955 6956
spec 6529 6461 6530
spec 6957 6901 6958
subst 6917 6919 6470 6954 6959
refl 6913
law 6961
subst 6916 6912 6470 6960 6962
+ 112 6500
+ 1812 113
= 6964 6965
spec 6529 64 6530
spec 6966 6902 6967
subst 6911 6913 6471 6963 6968
= 6459 113
= 6458 1
+ 1 2486
+ 51 6972
* 6973 6524
* 5 127
+ 5 6975
+ 51 6976
* 6977 6905
= 6978 1
+ 6461 6651
+ 64 6980
+ 6524 6981
+ 6483 6653
+ 1812 6983
+ 6905 6984
= 6985 1
+ 6465 899
+ 6462 6987
+ 6461 6988
+ 64 6989
+ 5 6990
+ 6488 6484
+ 6485 6992
+ 6483 6993
+ 1812 6994
+ 17 6995
= 6996 1
+ 5 6989
+ 64 6998
+ 17 6994
+ 1812 7000
= 7001 6500
= 7000 1
+ 5 6988
+ 6461 7004
+ 17 6993
+ 6483 7006
= 7007 6507
= 7006 1
+ 5 6987
+ 6462 7010
+ 17 6992
+ 6485 7012
= 7013 6514
+ 17 6521
+ 6488 25
= 7015 7016
spec 6083 6465 6084
spec 7017 899 7018
refl 7011
law 7020
subst 7014 7010 6900 7019 7021
+ 17 6514
+ 6485 25
= 7023 7024
spec 6083 6462 6084
spec 7025 6987 7026
subst 7009 7011 6901 7022 7027
refl 7005
law 7029
subst 7008 7004 6901 7028 7030
+ 17 6507
+ 6483 25
= 7032 7033
spec 6083 6461 6084
spec 7034 6988 7035
subst 7003 7005 6902 7031 7036
refl 6999
law 7038
subst 7002 6998 6902 7037 7039
+ 17 6500
+ 1812 25
= 7041 7042
spec 6083 64 6084
spec 7043 6989 7044
subst 6997 6999 6903 7040 7045
+ 899 6981
+ 5 7047
+ 6484 6984
+ 17 7049
= 7050 25
= 7049 1
+ 899 6980
+ 64 7053
+ 6484 6983
+ 1812 7055
= 7056 6500
= 7055 1
+ 899 6651
+ 6461 7059
+ 6484 6653
+ 6483 7061
= 7062 6507
= 7061 1
+ 899 6465
+ 6462 7065
+ 6484 6488
+ 6485 7067
= 7068 6514
spec 6540 6465 6541
refl 7066
law 7071
subst 7069 7065 6987 7070 7072
+ 6484 6514
+ 6485 6538
= 7074 7075
+ 5654 8
+ 5654 1
+ 5 7078
= 7077 7079
all 7080
spec 34 899 984
spec 7081 6462 7082
spec 7076 6465 7083
subst 7064 7066 6988 7073 7084
refl 7060
law 7086
subst 7063 7059 6988 7085 7087
+ 6484 6507
+ 6483 6538
= 7089 7090
spec 7081 6461 7082
spec 7091 6651 7092
subst 7058 7060 6989 7088 7093
refl 7054
law 7095
subst 7057 7053 6989 7094 7096
+ 6484 6500
+ 1812 6538
= 7098 7099
spec 7081 64 7082
spec 7100 6980 7101
subst 7052 7054 6990 7097 7102
refl 7048
law 7104
subst 7051 7047 6990 7103 7105
+ 6905 1
+ 17 6538
= 7107 7108
spec 5731 899 5732
spec 7109 6981 7110
subst 6986 7048 6991 7106 7111
subst 6986 6991 6903 7046 7112
* 51 6524
* 6972 6524
+ 7114 7115
* 51 6905
* 6976 6905
+ 7117 7118
= 7119 1
+ 6524 7115
+ 6905 7118
= 7122 7107
= 7118 1
+ 6461 6465
+ 6858 7125
+ 6483 6488
+ 6860 7127
= 7128 1
+ 6462 7125
+ 64 7130
+ 6485 7127
+ 1812 7132
= 7133 6500
+ 6485 6507
+ 6483 6514
= 7135 7136
+ 6581 1
+ 5 7138
= 6584 7139
all 7140
spec 34 6462 984
spec 7141 6461 7142
spec 7137 6465 7143
refl 7131
law 7145
subst 7134 7130 6980 7144 7146
spec 6863 7125 6864
subst 7129 7131 6981 7147 7148
* 2486 6524
+ 6868 7150
* 5 6905
* 6975 6905
+ 7152 7153
= 7154 1
+ 6858 7150
+ 6860 7153
= 7157 6861
= 7153 1
* 2486 5
* 2486 899
+ 7160 7161
* 6975 17
* 6975 6484
+ 7163 7164
= 7165 1
+ 6461 7161
+ 6483 7164
= 7168 6507
= 7164 1
* 112 899
* 1 7171
* 127 6484
* 5 7173
= 7174 59
= 7173 1
* 348 112
* 721 127
= 7178 2488
refl 7177
law 7180
subst 7179 348 899 6877 7181
= 1 7178
* 721 1
* 127 238
= 7184 7185
all 6348
spec 86 112 984
spec 7187 17 7188
spec 7186 112 7189
subst 7183 7177 7171 7190 7181
subst 7176 7177 6706 7182 7191
subst 7176 6706 6464 6720 7192
refl 7172
law 7194
subst 7175 7171 6464 7193 7195
* 6975 1
* 5 1897
= 7197 7198
spec 85 112 6333
spec 7199 899 7200
subst 7170 7172 6465 7196 7201
refl 7167
law 7203
subst 7169 7161 6465 7202 7204
+ 1 7164
= 7165 7206
= 7163 1
* 1 148
* 5 146
= 7210 59
spec 2489 5 2490
refl 7209
law 7213
subst 7211 148 1810 7212 7214
spec 7199 5 7200
subst 7208 7209 6461 7215 7216
refl 7162
law 7218
subst 7207 7160 6461 7217 7219
subst 7166 7167 7125 7205 7220
* 6975 25
+ 7163 7197
= 7222 7223
* 1575 8
* 1575 5
* 1575 1
+ 7226 7227
= 7225 7228
all 7229
spec 74 2486 984
spec 7230 5 7231
spec 7224 899 7232
subst 7159 7162 7125 7221 7233
refl 7156
law 7235
subst 7158 7150 7125 7234 7236
+ 1 7153
= 7154 7238
refl 7151
law 7240
subst 7239 6868 6858 6873 7241
subst 7155 7156 7126 7237 7242
* 6976 1
+ 59 7197
= 7244 7245
spec 79 2486 5905
spec 7246 6524 7247
subst 7124 7151 7126 7243 7248
subst 7124 7126 6981 7149 7249
refl 7121
law 7251
subst 7123 7115 6981 7250 7252
+ 1 7118
= 7119 7254
= 7117 1
* 51 899
+ 6300 7257
* 51 6484
+ 5366 7259
= 7260 1
+ 5 7257
+ 17 7259
= 7263 25
spec 56 899 984
refl 7262
law 7266
subst 7264 7257 899 7265 7267
+ 1 7259
= 7260 7269
spec 56 5 984
refl 7258
law 7272
subst 7270 6300 5 7271 7273
subst 7261 7262 6524 7268 7274
* 51 25
+ 5366 55
= 7276 7277
* 51 8
+ 6300 55
= 7279 7280
all 7281
spec 74 51 984
spec 7282 5 7283
spec 7278 899 7284
subst 7256 7258 6524 7275 7285
refl 7116
law 7287
subst 7255 7114 6524 7286 7288
subst 7120 7121 6982 7253 7289
* 6977 1
+ 55 7244
= 7291 7292
spec 5996 6972 5997
spec 7293 6524 7294
subst 6979 7116 6982 7290 7295
subst 6979 6982 6903 7113 7296
* 6973 445
* 6977 722
= 7299 7291
refl 7298
law 7301
subst 7300 445 6524 6881 7302
* 1 722
= 6458 7304
= 666 1
+ 6972 51
+ 6976 51
= 7308 1
+ 51 2486
+ 1 7310
+ 5 216
+ 51 8
= 7312 7313
spec 34 1 984
spec 33 51 7315
spec 7314 2486 7316
+ 2486 51
+ 1 7318
+ 6975 51
+ 5 7320
= 7321 8
+ 6975 1
+ 1 6975
= 7323 7324
spec 15 2486 984
spec 7325 51 7326
refl 7319
law 7328
subst 7322 7318 7310 7327 7329
+ 6976 1
+ 5 7323
= 7331 7332
spec 22 2486 5774
spec 7333 51 7334
subst 7309 7319 7311 7330 7335
subst 7309 7311 6973 7317 7336
s 6972
= 1 7308
+ 6972 0
s 7340
+ 6976 0
s 7342
= 7343 193
add0 6972
law 7345
refl 7341
law 7347
subst 7344 7340 6972 7346 7348
addS 6972 0
law 7350
subst 7309 7341 7338 7349 7351
refl 7307
law 7353
subst 7339 7307 7338 7352 7354
= 666 193
= 568 1
* 6626 1
* 5974 5
= 7359 1
+ 55 238
+ 6300 731
= 7362 1
+ 1 238
+ 5 731
= 7365 8
refl 7364
law 7367
subst 7366 238 2486 2491 7368
+ 1 731
= 7362 7370
refl 7361
law 7372
subst 7371 55 1 6393 7373
subst 7363 7364 6972 7369 7374
* 5974 1
+ 55 1897
= 7376 7377
spec 5996 112 5997
spec 7378 1 7379
subst 7360 7361 6972 7375 7380
= 568 64
refl 288
law 7383
subst 7382 283 6626 6851 7384
subst 7357 7358 6972 7381 7385
refl 444
law 7387
subst 7356 288 6972 7386 7388
subst 7306 7338 7307 7355 7389
subst 7306 7307 6973 7337 7390
refl 446
law 7392
subst 7305 444 6973 7391 7393
subst 6971 7298 6974 7303 7394
subst 6971 6974 6903 7297 7395
refl 447
law 7397
subst 6970 446 6903 7396 7398
subst 6460 6904 6471 6969 7399
subst 6460 6471 451 6899 7400
gen 7401
gen 7402
gen 7403
gen 7404
mp 456 6457 7405
intro 7406
imp 423 5197
all 7408
imp 7409 89
all 7410
imp 7411 89
imp 204 7412
all 7413
spec 7413 1 984
spec 92 1 984
mp 92 7415 7416
intro 7417
imp 287 5197
all 7419
imp 7420 89
all 7421
imp 7422 89
imp 379 7423
imp 7413 7424
all 7425
= 7 0
imp 7427 89
all 7428
imp 7429 89
imp 7430 434
all 7431
imp 7432 89
all 7433
imp 7434 89
imp 97 7435
ind 7413
s 2918
* 7438 1
* 303 0
s 7440
= 7439 7441
imp 7442 89
all 7443
imp 7444 89
imp 7430 7445
all 7446
spec 7433 0 984
spec 181 1 984
imp 97 186
imp 3739 7450
= 665 17
imp 7452 89
all 7453
imp 7454 89
imp 108 3072
imp 7455 7456
all 7457
spec 125 193 984
spec 7458 0 7459
spec 7451 1 7460
mp 7430 7461 984
mp 97 7462 2573
mp 180 7449 7463
intro 7464
dne 7465
intro 7466
gen 7467
mp 7447 7448 7468
intro 7469
intro 7470
mp 7436 7437 7471
spec 4418 5 4419
mp 102 7473 4421
mp 379 7474 984
mp 204 984 7475
= 7 561
imp 7477 89
all 7478
imp 7479 89
* 1043 17
s 7481
= 5207 7482
imp 7483 89
all 7484
imp 7485 89
imp 7480 7486
all 7487
imp 7488 89
all 7489
imp 7490 89
* 384 5
= 7492 5409
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
= 169 112
imp 7499 89
all 7500
imp 7501 89
* 514 5
= 7503 5420
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 756 7510
imp 5355 7511
imp 3878 7512
imp 2325 7513
imp 2908 3921
imp 229 7515
all 7516
* 685 5
s 5452
= 7518 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 379 7526
imp 4007 7527
imp 7517 7528
imp 2364 7529
all 7530
= 216 519
imp 7532 89
all 7533
imp 7534 89
= 59 690
imp 7536 89
all 7537
imp 7538 89
imp 363 7539
imp 229 7540
all 7541
* 3179 5
* 4096 1
s 7544
= 7543 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 379 7552
imp 375 7553
imp 7542 7554
imp 7535 7555
all 7556
all 7557
spec 400 112 984
spec 7558 17 7559
spec 7531 17 7560
spec 7514 5 7561
mp 359 7562 984
mp 371 7563 984
mp 1063 7564 1065
mp 7502 7565 984
= 7 563
imp 7567 89
all 7568
imp 7569 89
* 5541 17
s 7571
= 5569 7572
imp 7573 89
all 7574
imp 7575 89
imp 7570 7576
all 7577
imp 7578 89
all 7579
imp 7580 89
= 7 1539
imp 7582 89
all 7583
imp 7584 89
* 4180 1
* 4214 17
s 7587
= 7586 7588
imp 7589 89
all 7590
imp 7591 89
imp 7585 7592
all 7593
imp 7594 89
all 7595
imp 7596 89
* 127 7572
+ 7598 17
* 5541 7599
s 7600
= 5569 7601
imp 7602 89
all 7603
imp 7604 89
imp 7570 7605
all 7606
* 17 5409
+ 7608 1
spec 7595 7609 984
* 3179 1
= 7611 5
imp 7612 89
all 7613
imp 7614 89
s 5646
* 5256 7616
* 112 7616
+ 7618 5
* 1043 7619
s 7620
= 1 7601
* 5541 1
s 7623
* 127 7624
+ 7625 1
* 5541 7626
s 7627
* 5543 7624
= 7628 7629
* 4214 1
s 7631
* 5 7632
+ 7633 1
* 4214 7634
s 7635
* 4214 5
s 7637
* 7638 7632
= 7636 7639
all 7640
spec 411 1043 984
spec 7641 112 7642
spec 7630 5 7643
refl 7621
law 7645
subst 7622 7621 7617 7644 7646
imp 1926 89
* 5543 7572
= 5569 7649
imp 7650 89
all 7651
imp 7652 89
* 4214 364
s 7654
= 7611 7655
imp 7656 89
all 7657
imp 7658 89
* 7655 5
= 7611 7660
imp 7661 89
all 7662
imp 7663 89
imp 7659 7664
= 5500 17
imp 7666 89
all 7667
imp 7668 89
= 5500 69
imp 7670 89
all 7671
imp 7672 89
imp 7669 7673
all 7674
* 193 512
s 7676
spec 249 7677 984
spec 7675 5256 7678
spec 7665 7616 7679
= 7586 7655
imp 7681 89
all 7682
imp 7683 89
imp 2329 7684
spec 7685 1 984
spec 209 127 5145
spec 252 1 984
spec 251 127 7688
mp 7570 7689 984
mp 3219 7687 7690
mp 7648 7691 984
mp 730 7686 7692
mp 5573 7680 7693
mp 7653 984 7694
intro 7695
* 4214 112
s 7697
* 7655 7698
= 7586 7699
imp 7700 89
all 7701
imp 7702 89
subst 1147 1 127 984 1235
* 1539 690
s 7705
* 7706 1
= 7707 5
imp 7708 89
all 7709
imp 7710 89
* 7616 5256
= 1 7649
* 5543 1
* 1 5543
= 7714 7715
spec 66 5256 984
spec 7716 7616 7717
refl 7617
law 7719
subst 7713 7617 7712 7718 7720
* 563 519
s 7722
* 7723 1
= 7724 7572
imp 7725 89
all 7726
imp 7727 89
= 7707 7698
imp 7729 89
all 7730
imp 7731 89
* 7698 5
= 7707 7733
imp 7734 89
all 7735
imp 7736 89
imp 7732 7737
* 1472 866
s 7739
* 7740 1
= 7741 17
imp 7742 89
all 7743
imp 7744 89
= 7741 69
imp 7746 89
all 7747
imp 7748 89
imp 7745 7749
all 7750
* 561 512
s 7752
spec 249 7753 984
spec 7751 7616 7754
spec 7738 5256 7755
* 7753 17
= 7757 7616
spec 7726 17 984
mp 7758 7759 984
intro 7760
mp 7728 7756 7761
subst 7711 7712 7617 7721 7762
subst 7703 127 1 7704 7763
mp 7653 984 7764
intro 7765
mp 7648 7696 7766
intro 7767
dne 7768
subst 7615 7617 7621 7647 7769
intro 7770
gen 7771
mp 7607 7610 7772
intro 7773
mp 7597 984 7774
intro 7775
gen 7776
mp 7495 984 7777
intro 7778
dne 7779
mp 7581 984 7780
intro 7781
gen 7782
mp 7498 7566 7783
intro 7784
dne 7785
mp 7491 984 7786
intro 7787
gen 7788
mp 7411 7476 7789
intro 7790
dne 7791
intro 7792
intro 7793
gen 7794
mp 7426 7472 7795
mp 7414 7418 7796
intro 7797
intro 7798
gen 7799
gen 7800
mp 443 7407 7801
intro 7802
s 148
* 17 7804
+ 7805 5
* 112 7806
s 7807
= 7808 1
* 17 17
* 5 7810
* 1 7811
+ 2532 1812
+ 7812 7813
+ 51 7814
s 348
* 7816 7804
= 1 7817
= 7817 1
+ 51 1812
+ 51 2532
* 7820 7821
+ 51 899
+ 51 1810
* 7823 7824
= 7825 1
+ 7812 1812
+ 7821 7827
* 5 6464
+ 7829 899
+ 7824 7830
= 7831 1
+ 2532 7827
+ 51 7833
+ 1810 7830
+ 51 7835
= 7836 216
+ 7829 1
+ 1810 7838
+ 1810 1
+ 7829 7840
= 7839 7841
+ 915 8
+ 915 1
+ 5 7844
= 7843 7845
all 7846
spec 34 2532 984
spec 7847 7812 7848
spec 7842 1812 7849
refl 7834
law 7851
subst 7837 7833 7814 7850 7852
+ 7824 1
+ 51 7840
= 7854 7855
+ 5992 1
= 7857 7313
all 7858
spec 23 51 984
spec 7859 2532 7860
spec 7856 7827 7861
subst 7832 7834 7815 7853 7862
* 51 7821
* 1812 7821
+ 7864 7865
* 51 7824
* 899 7824
+ 7867 7868
= 7869 1
+ 7821 7865
+ 7824 7868
= 7872 7854
= 7868 1
+ 1812 7812
+ 1 899
= 900 7876
spec 15 1812 984
spec 7877 7812 7878
* 1812 2532
+ 6778 7880
* 899 51
* 899 1810
+ 7882 7883
= 7884 1
+ 1812 7880
+ 899 7883
= 7887 900
= 7883 1
* 1 7810
* 5 7890
* 5 6463
* 17 7892
= 7893 1
* 64 7810
spec 6787 7810 6788
* 59 7810
* 69 6463
* 1 6463
= 7898 7899
= 70 2532
spec 66 5 984
spec 7901 1 7902
refl 7897
law 7904
subst 7900 59 64 7903 7905
= 1 7898
* 148 1
* 112 59
= 7908 7909
all 7910
spec 86 5 984
spec 7911 1 7912
spec 84 7810 7913
subst 7907 7897 7891 7914 7905
subst 7894 7897 7895 7906 7915
subst 7894 7895 7812 7896 7916
* 17 2532
* 5 7918
* 112 1810
* 17 7920
= 7921 70
= 7920 1
* 2532 17
* 1810 1
* 5 238
= 7925 7926
spec 85 17 6333
spec 7927 17 7928
* 70 17
* 148 112
= 7931 2486
= 238 2486
spec 66 17 984
spec 7933 1 7934
refl 7930
law 7936
subst 7932 70 2532 7935 7937
= 1 7931
spec 6717 1 6718
spec 7910 17 7940
subst 7939 7930 7918 7941 7937
subst 7923 7930 7924 7938 7942
subst 7923 7924 7890 7929 7943
refl 7919
law 7945
subst 7922 7918 7890 7944 7946
* 17 238
= 6805 7948
spec 7911 17 7912
spec 7949 2532 7950
subst 7889 7919 7891 7947 7951
subst 7889 7891 7812 7917 7952
refl 7886
law 7954
subst 7888 7880 7812 7953 7955
+ 1 7883
= 7884 7957
spec 53 1812 984
refl 7881
law 7960
subst 7958 6778 1812 7959 7961
subst 7885 7886 7875 7956 7962
* 899 216
+ 7882 6805
= 7964 7965
* 6484 8
* 6484 5
+ 7968 6711
= 7967 7969
all 7970
spec 74 1812 984
spec 7971 51 7972
spec 7966 2532 7973
subst 7874 7881 7875 7963 7974
subst 7874 7875 7827 7879 7975
refl 7871
law 7977
subst 7873 7865 7827 7976 7978
+ 1 7868
= 7869 7980
= 7867 1
* 51 51
* 51 2532
+ 7983 7984
* 51 1810
+ 7983 7986
= 7987 1
+ 51 7984
+ 51 7986
= 7990 216
spec 56 2532 984
refl 7989
law 7993
subst 7991 7984 2532 7992 7994
+ 1 7986
= 7987 7996
spec 56 51 984
refl 7985
law 7999
subst 7997 7983 51 7998 8000
subst 7988 7989 7821 7995 8001
* 51 216
+ 7983 55
= 8003 8004
spec 7282 51 7283
spec 8005 2532 8006
subst 7982 7985 7821 8002 8007
refl 7866
law 8009
subst 7981 7864 7821 8008 8010
subst 7870 7871 7828 7979 8011
* 7823 1
+ 55 6805
= 8013 8014
spec 5996 1812 5997
spec 8015 7821 8016
subst 7826 7866 7828 8012 8017
subst 7826 7828 7815 7863 8018
* 7820 402
* 7823 7804
= 8021 8013
= 7804 1
+ 2532 51
+ 1 1810
= 7840 8025
spec 15 2532 984
spec 8026 51 8027
s 2532
+ 1810 51
= 1 8030
= 8030 1
+ 2532 0
s 8033
+ 1810 0
s 8035
= 8036 193
add0 2532
law 8038
refl 8034
law 8040
subst 8037 8033 2532 8039 8041
addS 2532 0
law 8043
subst 8032 8034 8029 8042 8044
refl 8024
law 8046
subst 8031 8024 8029 8045 8047
= 7804 193
refl 402
law 8050
subst 8049 70 2532 7935 8051
subst 8023 8029 8024 8048 8052
subst 8023 8024 7821 8028 8053
refl 8020
law 8055
subst 8022 402 7821 8054 8056
* 1 7804
= 7817 8058
= 7816 1
+ 1812 51
spec 7877 51 7878
s 1812
+ 899 51
= 1 8064
= 8064 1
+ 1812 0
s 8067
+ 899 0
s 8069
= 8070 193
add0 1812
law 8072
refl 8068
law 8074
subst 8071 8067 1812 8073 8075
addS 1812 0
law 8077
subst 8066 8068 8063 8076 8078
refl 8061
law 8080
subst 8065 8061 8063 8079 8081
= 7816 193
spec 7933 5 7934
refl 407
law 8085
subst 8083 69 1812 8084 8086
subst 8060 8063 8061 8082 8087
subst 8060 8061 7820 8062 8088
refl 408
law 8090
subst 8059 407 7820 8089 8091
subst 7819 8020 7822 8057 8092
subst 7819 7822 7815 8019 8093
subst 7818 408 7815 8094 8091
+ 7814 51
+ 1810 899
+ 7829 8097
+ 8098 51
= 8099 1
+ 51 7813
+ 7812 8101
+ 7829 216
+ 51 7838
= 8103 8104
* 17 6487
+ 8106 8
+ 8106 1
+ 5 8108
= 8107 8109
all 8110
spec 34 7812 984
spec 8111 51 8112
spec 8105 7813 8113
+ 7813 51
+ 7812 8115
+ 8097 51
+ 7829 8117
= 8118 7838
= 8117 1
+ 2532 7820
+ 1810 216
= 8122 7855
spec 7847 51 7848
spec 8123 1812 8124
+ 2532 8061
+ 1810 8064
= 8127 7840
refl 8126
law 8129
subst 8128 8061 7820 8062 8130
+ 8097 1
+ 1810 900
= 8132 8133
+ 915 5
+ 8135 1
= 8136 7843
all 8137
spec 23 2532 984
spec 8138 1812 8139
spec 8134 51 8140
subst 8120 8126 8121 8131 8141
subst 8120 8121 8101 8125 8142
refl 8116
law 8144
subst 8119 8115 8101 8143 8145
+ 8098 1
+ 7829 8132
= 8147 8148
+ 8106 5
+ 8150 1
= 8151 8107
all 8152
spec 23 7812 984
spec 8153 7813 8154
spec 8149 51 8155
subst 8100 8116 8102 8146 8156
subst 8100 8102 7815 8114 8157
s 7814
= 1 8099
+ 7814 0
s 8161
+ 8098 0
s 8163
= 8164 193
add0 7814
law 8166
refl 8162
law 8168
subst 8165 8161 7814 8167 8169
addS 7814 0
law 8171
subst 8100 8162 8159 8170 8172
refl 8096
law 8174
subst 8160 8096 8159 8173 8175
= 7808 193
= 7807 1
* 1 1812
+ 8179 5
+ 1 8180
* 17 8181
* 5 899
+ 8183 17
+ 5 8184
* 112 8185
= 8186 1
* 17 8180
+ 70 8188
* 112 8184
+ 148 8190
= 8191 1
+ 2532 8188
+ 1810 8190
= 8194 7840
= 8190 1
* 17 8179
+ 8197 69
* 112 8183
+ 8199 348
= 8200 1
+ 7812 69
+ 7829 348
= 8203 7838
refl 8202
law 8205
subst 8204 69 1812 8084 8206
+ 1 348
= 8200 8208
= 8199 1
* 17 1812
* 1 8211
* 5 7171
= 8213 59
= 7171 1
* 1812 17
spec 7949 17 7950
* 69 17
= 7177 2486
refl 8218
law 8220
subst 8219 69 1812 8084 8221
= 1 7177
* 348 1
* 112 70
= 8224 8225
spec 6717 5 6718
spec 8226 17 8227
subst 8223 8218 8211 8228 8221
subst 8215 8218 8216 8222 8229
subst 8215 8216 7811 8217 8230
refl 8212
law 8232
subst 8214 8211 7811 8231 8233
* 2532 1812
spec 7927 1812 7928
* 70 1812
* 148 899
= 8238 6462
refl 8237
law 8240
subst 8239 70 2532 7935 8241
= 1 8238
spec 7910 1812 7940
subst 8243 8237 8197 8244 8241
subst 8210 8237 8235 8242 8245
subst 8210 8235 8212 8236 8246
subst 8210 8212 7812 8234 8247
refl 8198
law 8249
subst 8209 8197 7812 8248 8250
subst 8201 8202 7827 8207 8251
+ 8183 1
* 112 8253
+ 8199 238
= 8254 8255
spec 6684 8179 6685
spec 8256 5 8257
subst 8196 8198 7827 8252 8258
refl 8193
law 8260
subst 8195 8188 7827 8259 8261
+ 1 8190
= 8191 8263
refl 8189
law 8265
subst 8264 70 2532 7935 8266
subst 8192 8193 7833 8262 8267
spec 6684 1 6685
spec 5841 8180 8269
subst 8187 8189 7833 8268 8270
subst 8187 7833 7814 7850 8271
= 7807 238
= 7806 1
+ 8180 1
+ 8184 5
= 8276 1
+ 8179 13
+ 8183 8
+ 5 8253
= 8279 8280
* 17 6484
+ 8282 8
+ 8282 1
+ 5 8284
= 8283 8285
all 8286
spec 34 8179 984
spec 8287 1 8288
spec 8281 5 8289
+ 8179 8
+ 8183 18
= 8292 8253
refl 8291
law 8294
subst 8293 8 13 6041 8295
+ 8184 1
+ 8183 25
= 8297 8298
+ 8282 5
+ 8300 1
= 8301 8283
all 8302
spec 23 8179 984
spec 8303 5 8304
spec 8299 1 8305
subst 8277 8291 8278 8296 8306
subst 8277 8278 8181 8290 8307
= 7806 13
= 7805 1
* 5 7821
* 17 7824
= 8312 1
+ 5 8179
spec 5171 8179 5172
* 5 2532
+ 5825 8316
* 17 1810
+ 5828 8318
= 8319 1
+ 5 8316
+ 17 8318
= 8322 25
= 8318 1
* 64 17
spec 6787 17 6788
* 59 17
* 69 112
= 8328 2486
refl 8327
law 8330
subst 8329 59 64 7903 8331
= 1 8328
spec 84 17 7913
subst 8333 8327 8316 8334 8331
subst 8324 8327 8325 8332 8335
subst 8324 8325 8179 8326 8336
refl 8321
law 8338
subst 8323 8316 8179 8337 8339
+ 1 8318
= 8319 8341
refl 8317
law 8343
subst 8342 5825 5 5851 8344
subst 8320 8321 8314 8340 8345
spec 5858 2532 5859
subst 8313 8317 8314 8346 8347
subst 8313 8314 8180 8315 8348
= 7805 70
refl 403
law 8351
subst 8350 402 7821 8054 8352
subst 8310 8311 8180 8349 8353
refl 404
law 8355
subst 8309 403 8180 8354 8356
subst 8274 8275 8181 8308 8357
refl 405
law 8359
subst 8273 404 8181 8358 8360
subst 8178 8182 7814 8272 8361
refl 406
law 8363
subst 8177 405 7814 8362 8364
subst 7809 8159 8096 8176 8365
subst 7809 8096 7815 8158 8366
subst 7809 7815 408 8095 8367
gen 8368
gen 8369
gen 8370
mp 412 7803 8371
intro 8372
* 848 5
* 7753 1
s 8375
= 8374 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
= 58 364
imp 8384 89
all 8385
spec 3877 193 984
spec 220 1 984
mp 220 8387 8388
= 113 127
imp 8390 89
all 8391
imp 8392 89
imp 635 186
imp 3701 8394
spec 7458 17 7459
spec 8395 112 8396
+ 193 5
= 8398 17
spec 421 5 984
+ 6 17
= 8401 1
+ 51 13
+ 168 5
= 1 8404
= 8404 1
+ 51 17
+ 8407 5
= 8408 1
+ 51 18
= 8410 216
refl 7313
law 8412
subst 8411 8 13 6041 8413
+ 8407 1
+ 51 25
= 8415 8416
spec 7859 5 7860
spec 8417 1 8418
subst 8409 7313 8403 8414 8419
= 8404 13
= 168 1
+ 5 51
spec 5171 51 5172
+ 17 51
= 1 8425
= 8425 1
+ 5 0
s 8428
+ 17 0
s 8430
= 8431 193
add0 5
law 8433
refl 8429
law 8435
subst 8432 8428 5 8434 8436
addS 5 0
law 8438
subst 8427 8429 6 8437 8439
refl 8423
law 8441
subst 8426 8423 6 8440 8442
subst 8422 8423 5992 8424 8443
refl 7
law 8445
subst 8421 6 5992 8444 8446
subst 8406 7857 8403 8420 8447
subst 8405 7 8403 8448 8446
+ 216 5
spec 7859 1 7860
spec 7858 5 8451
= 8401 42
= 6 1
+ 1 51
spec 15 1 984
spec 14 51 8456
= 1 8423
= 8423 1
s 2498
= 8429 193
add0 1
law 8462
refl 8460
law 8464
subst 8461 2498 1 8463 8465
addS 1 0
law 8467
subst 8459 8460 193 8466 8468
refl 8455
law 8470
subst 8458 8455 193 8469 8471
subst 8454 8455 216 8457 8472
refl 8398
law 8474
subst 8453 193 216 8473 8475
subst 8402 8450 8403 8452 8476
subst 8402 8403 7 8449 8477
subst 8402 7 17 984 8478
mp 8399 8400 8479
intro 8480
mp 423 8397 8481
mp 8393 8482 984
mp 756 8389 8483
* 996 5
s 7724
= 8485 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
* 848 1
* 847 847
* 847 8495
s 8496
= 8494 8497
imp 8498 89
all 8499
= 216 847
imp 8501 89
all 8502
imp 8503 89
spec 346 380 984
= 216 568
imp 8506 89
all 8507
imp 8508 89
imp 229 8509
imp 2851 8510
spec 236 168 984
spec 8511 364 8512
mp 2847 8513 5387
mp 2364 8514 984
mp 8504 8505 8515
* 1028 5
s 7707
= 8517 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
* 561 17
* 561 995
* 8526 8527
+ 8528 5
* 996 8529
= 8530 8486
imp 8531 89
all 8532
imp 8533 89
* 283 847
* 2944 8535
+ 8536 1
spec 8523 8537 984
* 848 8537
* 7753 8536
s 8540
= 8539 8541
spec 8532 8536 984
= 8530 1
* 848 8536
+ 8545 8494
* 996 8528
+ 8547 8485
= 8548 1
+ 8545 8497
* 995 995
* 995 8551
s 8552
+ 8547 8553
= 8554 1
* 513 8536
s 8556
+ 8545 8557
* 883 8528
s 8559
+ 8547 8560
= 8561 1
+ 848 513
* 8563 8536
s 8564
+ 996 883
* 8566 8528
s 8567
* 1 8528
s 8569
= 8568 8570
= 1 7723
= 7723 1
+ 283 168
* 8574 512
s 8575
+ 561 283
* 8577 519
s 8578
= 8579 1
+ 847 513
s 8581
= 1 8566
+ 996 1
+ 995 1
s 8585
= 8584 8586
spec 11 847 984
spec 8587 513 8588
refl 8563
law 8590
subst 8583 8563 8582 8589 8591
= 8579 193
* 8577 1
+ 571 288
= 8594 8595
+ 563 5
* 8597 1
+ 4621 59
= 8598 8599
all 8600
spec 80 283 984
spec 8601 168 8602
spec 8596 512 8603
refl 8576
law 8605
subst 8593 8575 8581 8604 8606
subst 8580 8582 8563 8592 8607
* 1 519
s 8609
= 7723 8610
+ 283 17
s 8612
= 1 8577
addS 283 17
law 8615
refl 8574
law 8617
subst 8614 8574 8613 8616 8618
= 563 193
+ 561 112
= 1 8621
refl 8612
law 8623
subst 8622 8612 127 984 8624
refl 561
law 8626
subst 8620 127 8612 8625 8627
subst 6004 8613 8574 8619 8628
refl 7753
law 8630
subst 8611 561 8574 8629 8631
subst 8573 8576 8563 8608 8632
subst 8572 7753 8563 8633 8631
refl 8565
law 8635
subst 8571 8563 7753 8634 8636
+ 8545 8556
s 8638
+ 8547 8559
s 8640
= 8641 193
= 1 8567
* 8566 1
* 996 1
* 883 1
+ 8645 8646
= 8644 8647
+ 1028 5
* 8649 1
* 1028 1
+ 8651 59
= 8650 8652
all 8653
spec 80 848 984
spec 8654 513 8655
spec 8648 8536 8656
refl 8564
law 8658
subst 8643 8564 8638 8657 8659
refl 8639
law 8661
subst 8642 8638 8564 8660 8662
addS 8545 8556
law 8664
subst 8562 8639 8565 8663 8665
subst 8562 8565 8541 8637 8666
+ 8547 193
= 8554 8668
= 1 8559
= 8559 1
* 168 2944
* 512 8535
* 8672 8673
* 519 8527
* 1 8675
= 8676 8552
* 283 8526
= 1 8678
= 8678 1
* 283 2930
* 283 17
* 561 8682
= 8683 571
refl 8681
law 8685
subst 8684 2930 512 984 8686
+ 8183 1810
+ 1812 8688
+ 5 8689
= 1 8683
= 8683 1
+ 5 1812
* 6626 8693
* 5974 6466
= 8695 1
+ 8693 8688
+ 6466 1
+ 17 900
= 8698 8699
spec 5731 1812 5732
spec 8700 8688 8701
* 51 8693
* 112 8693
+ 8703 8704
* 51 6466
* 127 6466
+ 8706 8707
= 8708 1
+ 8693 8704
+ 6466 8707
= 8711 8698
= 8707 1
+ 1810 8183
+ 1 915
= 7844 8715
spec 15 1810 984
spec 8716 8183 8717
* 112 1812
+ 148 8719
* 127 899
+ 146 8721
= 8722 1
+ 1810 8719
+ 915 8721
= 8725 7844
= 8721 1
* 5 348
* 17 721
= 8729 70
refl 8728
law 8731
subst 8730 348 899 6877 8732
* 1810 17
* 915 1
* 17 1897
= 8735 8736
spec 7911 112 7912
spec 8737 17 8738
* 148 17
* 146 112
= 8741 2486
refl 8740
law 8743
subst 8742 148 1810 7212 8744
= 1 8741
* 146 1
* 127 70
= 8747 8748
spec 7187 5 7188
spec 8749 17 8750
subst 8746 8740 8719 8751 8744
subst 8727 8740 8734 8745 8752
subst 8727 8734 8728 8739 8753
subst 8727 8728 8183 8733 8754
refl 8724
law 8756
subst 8726 8719 8183 8755 8757
+ 1 8721
= 8722 8759
refl 8720
law 8761
subst 8760 148 1810 7212 8762
subst 8723 8724 8714 8758 8763
* 127 25
+ 146 1897
= 8765 8766
* 364 8
+ 2344 5989
= 8768 8769
all 8770
spec 74 112 984
spec 8771 5 8772
spec 8767 1812 8773
subst 8713 8720 8714 8764 8774
subst 8713 8714 8688 8718 8775
refl 8710
law 8777
subst 8712 8704 8688 8776 8778
+ 1 8707
= 8708 8780
= 8706 1
* 51 1812
+ 6300 8783
+ 5366 7257
= 8785 1
+ 5 8783
+ 17 7257
= 8788 25
spec 56 1812 984
refl 8787
law 8791
subst 8789 8783 1812 8790 8792
+ 1 7257
= 8785 8794
refl 8784
law 8796
subst 8795 6300 5 7271 8797
subst 8786 8787 8693 8793 8798
spec 7278 1812 7284
subst 8782 8784 8693 8799 8800
refl 8705
law 8802
subst 8781 8703 8693 8801 8803
subst 8709 8710 8697 8779 8804
spec 7378 8693 7379
subst 8696 8705 8697 8805 8806
subst 8696 8697 8690 8702 8807
* 6626 2930
* 5974 8682
= 8810 7376
= 8682 1
* 8407 5
* 6626 17
= 8814 1
+ 6300 69
+ 5366 348
= 8817 1
+ 5 69
+ 17 348
= 8820 25
refl 8819
law 8822
subst 8821 69 1812 8084 8823
= 8817 8208
refl 8816
law 8826
subst 8825 6300 5 7271 8827
subst 8818 8819 8693 8824 8828
= 7358 7361
spec 5996 17 5997
spec 8830 5 8831
subst 8815 8816 8693 8829 8832
= 8682 2532
= 283 1
spec 3519 51 3520
= 1 6833
= 6833 1
= 6838 193
add0 17
law 8840
refl 8431
law 8842
subst 8839 8430 17 8841 8843
addS 17 0
law 8845
subst 8838 8431 168 8844 8846
refl 8425
law 8848
subst 8837 8425 168 8847 8849
subst 8835 8425 8407 8836 8850
refl 2930
law 8852
subst 8834 168 8407 8851 8853
subst 8812 8813 8693 8833 8854
refl 8809
law 8856
subst 8811 2930 8693 8855 8857
* 1 8682
= 8683 8859
subst 8860 283 6626 6851 8686
subst 8692 8809 8694 8858 8861
subst 8692 8694 8690 8808 8862
subst 8691 8681 8690 8863 8686
+ 5 1810
* 8407 8865
+ 17 915
* 6626 8867
= 8868 1
+ 1812 8183
+ 8865 8870
+ 899 8282
+ 8867 8872
= 8873 1
+ 1810 8870
+ 5 8875
+ 915 8872
+ 17 8877
= 8878 25
= 8877 1
+ 1812 8714
+ 915 8282
+ 899 8882
= 8883 900
refl 8881
law 8885
subst 8884 8714 8688 8718 8886
+ 915 900
+ 899 7844
= 8888 8889
+ 6597 8
+ 6597 1
+ 5 8892
= 8891 8893
all 8894
spec 34 1810 984
spec 8895 1812 8896
spec 8890 8183 8897
subst 8880 8881 8689 8887 8898
refl 8876
law 8900
subst 8879 8875 8689 8899 8901
+ 8867 1
+ 17 7844
= 8903 8904
spec 5731 1810 5732
spec 8905 8870 8906
subst 8874 8876 8690 8902 8907
* 51 8865
* 17 8865
+ 8909 8910
* 51 8867
* 112 8867
+ 8912 8913
= 8914 1
+ 8865 8910
+ 8867 8913
= 8917 8903
= 8913 1
+ 69 8318
* 112 915
+ 348 8921
= 8922 1
+ 1812 8318
+ 899 8921
= 8925 900
= 8921 1
* 1812 112
spec 7949 112 7950
* 348 127
= 8930 2488
refl 8328
law 8932
subst 8931 69 1812 8084 8933
= 1 8930
spec 8226 112 8227
subst 8935 8328 8318 8936 8933
subst 8927 8328 8928 8934 8937
subst 8927 8928 8183 8929 8938
refl 8924
law 8940
subst 8926 8318 8183 8939 8941
+ 1 8921
= 8922 8943
refl 8920
law 8945
subst 8944 69 1812 8084 8946
subst 8923 8924 8870 8942 8947
* 112 25
+ 348 238
= 8949 8950
spec 6684 5 6685
spec 8951 1810 8952
subst 8919 8920 8870 8948 8953
refl 8916
law 8955
subst 8918 8910 8870 8954 8956
+ 1 8913
= 8914 8958
= 8912 1
+ 6300 7986
* 51 915
+ 5366 8962
= 8963 1
+ 5 7986
+ 17 8962
= 8966 25
spec 56 1810 984
refl 8965
law 8969
subst 8967 7986 1810 8968 8970
+ 1 8962
= 8963 8972
refl 8961
law 8974
subst 8973 6300 5 7271 8975
subst 8964 8965 8865 8971 8976
spec 7278 1810 7284
subst 8960 8961 8865 8977 8978
refl 8911
law 8980
subst 8959 8909 8865 8979 8981
subst 8915 8916 8871 8957 8982
spec 8830 8865 8831
subst 8869 8911 8871 8983 8984
subst 8869 8871 8690 8908 8985
* 8407 2944
* 6626 8526
= 8988 7358
= 8526 1
* 6626 5
* 5974 17
= 8992 1
+ 6300 148
+ 5366 146
= 8995 1
+ 5 148
+ 17 146
= 8998 25
refl 8997
law 9000
subst 8999 148 1810 7212 9001
+ 1 146
= 8995 9003
refl 8994
law 9005
subst 9004 6300 5 7271 9006
subst 8996 8997 8865 9002 9007
spec 7378 5 7379
subst 8993 8994 8865 9008 9009
= 8526 2532
refl 2944
law 9012
subst 9011 283 6626 6851 9013
subst 8990 8991 8865 9010 9014
refl 8987
law 9016
subst 8989 2944 8865 9015 9017
* 1 8526
= 8678 9019
refl 8672
law 9021
subst 9020 168 8407 8851 9022
subst 8680 8987 8866 9018 9023
subst 8680 8866 8690 8986 9024
subst 8680 8690 8681 8864 9025
subst 8680 8681 847 8687 9026
subst 8679 8672 847 9027 9022
* 995 1
= 9029 8552
= 1 8675
= 8675 1
* 512 283
* 9033 847
* 519 561
* 9035 995
* 1 995
= 9036 9037
* 519 1
= 9039 8609
spec 66 512 984
spec 9040 283 9041
refl 9034
law 9043
subst 9038 9033 847 9042 9044
= 1 9036
* 9035 1
* 519 571
= 9047 9048
* 2722 1
* 690 59
= 9050 9051
all 9052
spec 86 512 984
spec 9053 283 9054
spec 9049 847 9055
subst 9046 9034 8673 9056 9044
subst 9032 9034 8495 9045 9057
refl 8673
law 9059
subst 9031 8673 8495 9058 9060
refl 8496
law 9062
subst 9030 8495 8673 9061 9063
subst 8677 847 8672 9028 9064
* 8526 1
* 883 9066
* 8678 9039
= 9067 9068
* 5469 59
* 690 1
* 568 9071
= 9070 9072
all 9073
* 4618 59
* 3159 70
= 9075 9076
all 9077
all 9078
spec 354 168 984
spec 9079 512 9080
spec 9074 2944 9081
spec 9069 8535 9082
subst 8671 8674 8496 9065 9083
refl 8556
law 9085
subst 8670 8556 8496 9084 9086
refl 8550
law 9088
subst 8669 8496 8556 9087 9089
subst 8555 8558 8541 8667 9090
+ 8547 1
= 8548 9092
refl 8546
law 9094
subst 9093 8494 8497 984 9095
subst 8549 8550 8541 9091 9096
+ 8528 1
* 996 9098
+ 8547 8645
= 9099 9100
* 1028 8
+ 8517 8651
= 9102 9103
all 9104
spec 74 848 984
spec 9105 8536 9106
spec 9101 1 9107
subst 8544 8546 8541 9097 9108
mp 8542 8543 9109
intro 9110
mp 8534 8538 9111
intro 9112
mp 8525 984 9113
intro 9114
gen 9115
mp 8500 8516 9116
intro 9117
dne 9118
mp 8493 984 9119
intro 9120
gen 9121
mp 8386 8484 9122
intro 9123
dne 9124
mp 8383 984 9125
intro 9126
gen 9127
mp 378 984 9128
intro 9129
dne 9130
intro 9131
intro 9132
intro 9133
intro 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 401 8373 9139
intro 9140
* 721 69
= 9142 1
* 112 83
* 112 69
* 127 9145
= 9146 1
* 112 6786
* 146 148
= 1 9149
spec 8749 70 8750
refl 350
law 9152
subst 9150 350 9148 9151 9153
= 9146 1897
= 9145 1
* 17 148
= 1 9157
= 9157 1
= 9157 70
refl 6786
law 9161
subst 9160 70 2532 7935 9162
subst 9159 8316 8179 8337 9163
subst 9158 6786 8179 9164 9162
* 17 64
= 8719 1
* 1 69
= 8728 59
refl 9168
law 9170
subst 9169 69 1812 8084 9171
* 2532 5
spec 7927 5 7928
* 70 5
= 8740 2532
refl 9175
law 9177
subst 9176 70 2532 7935 9178
= 1 8740
spec 7910 5 7940
subst 9180 9175 9166 9181 9178
subst 9167 9175 9173 9179 9182
subst 9167 9173 9168 9174 9183
subst 9167 9168 8179 9172 9184
= 9145 238
refl 83
law 9187
subst 9186 59 64 7903 9188
subst 9156 9166 8179 9185 9189
subst 9156 8179 6786 9165 9190
refl 9144
law 9192
subst 9155 83 6786 9191 9193
subst 9147 9148 350 9154 9194
spec 7186 59 7189
subst 9143 9144 350 9195 9196
gen 9197
gen 9198
gen 9199
gen 9200
mp 355 9141 9201
intro 9202
spec 337 1 984
mp 229 9204 984
* 17 7810
s 9206
= 2933 9207
imp 9208 89
all 9209
imp 9210 89
s 59
* 6 9212
= 9213 341
spec 9209 9212 984
s 64
* 193 9216
* 1 1
* 1 9218
s 9219
= 9217 9220
subst 4194 5 193 984 4196
s 6
* 6 5
s 9224
* 9223 9225
= 9226 1
+ 9218 9219
+ 9218 9228
+ 9218 9229
+ 1 9230
+ 1 9231
+ 1 9232
+ 51 9233
+ 51 9234
* 193 193
* 193 9236
s 9237
* 6 6
* 6 9239
s 9240
= 1 9241
= 9241 1
+ 9234 51
+ 339 340
+ 339 9245
+ 339 9246
+ 5 9247
+ 5 9248
+ 5 9249
+ 51 9250
+ 9251 51
= 9252 1
+ 9233 51
+ 51 9254
+ 9250 51
+ 51 9256
= 9257 216
= 9256 1
+ 51 9232
+ 1 9260
spec 7314 9232 7316
+ 9232 51
+ 1 9263
+ 9249 51
+ 5 9265
= 9266 8
= 9265 1
+ 51 9231
+ 1 9269
spec 7314 9231 7316
+ 9231 51
+ 1 9272
+ 9248 51
+ 5 9274
= 9275 8
= 9274 1
+ 51 9230
+ 1 9278
spec 7314 9230 7316
+ 9230 51
+ 1 9281
+ 9247 51
+ 5 9283
= 9284 8
= 9283 1
+ 51 9229
+ 9218 9287
+ 339 216
+ 339 1
+ 51 9290
= 9289 9291
+ 7810 8
+ 7810 1
+ 5 9294
= 9293 9295
all 9296
spec 34 9218 984
spec 9297 51 9298
spec 9292 9229 9299
+ 9229 51
+ 9218 9301
+ 9246 51
+ 339 9303
= 9304 9290
= 9303 1
+ 51 9228
+ 9218 9307
spec 9292 9228 9299
+ 9228 51
+ 9218 9310
+ 9245 51
+ 339 9312
= 9313 9290
= 9312 1
+ 51 9219
+ 9218 9316
spec 9292 9219 9299
+ 9219 51
+ 9218 9319
+ 340 51
+ 339 9321
= 9322 9290
+ 340 1
+ 1 340
= 9324 9325
spec 15 9219 984
spec 9326 51 9327
refl 9320
law 9329
subst 9323 9319 9316 9328 9330
+ 9245 1
+ 339 9324
= 9332 9333
+ 7810 5
+ 9335 1
= 9336 9293
all 9337
spec 23 9218 984
spec 9338 9219 9339
spec 9334 51 9340
subst 9315 9320 9317 9331 9341
subst 9315 9317 9307 9318 9342
refl 9311
law 9344
subst 9314 9310 9307 9343 9345
+ 9246 1
+ 339 9332
= 9347 9348
spec 9338 9228 9339
spec 9349 51 9350
subst 9306 9311 9308 9346 9351
subst 9306 9308 9287 9309 9352
refl 9302
law 9354
subst 9305 9301 9287 9353 9355
+ 9247 1
+ 339 9347
= 9357 9358
spec 9338 9229 9339
spec 9359 51 9360
subst 9286 9302 9288 9356 9361
subst 9286 9288 9278 9300 9362
refl 9282
law 9364
subst 9285 9281 9278 9363 9365
+ 9248 1
+ 5 9357
= 9367 9368
spec 22 9230 5774
spec 9369 51 9370
subst 9277 9282 9279 9366 9371
subst 9277 9279 9269 9280 9372
refl 9273
law 9374
subst 9276 9272 9269 9373 9375
+ 9249 1
+ 5 9367
= 9377 9378
spec 22 9231 5774
spec 9379 51 9380
subst 9268 9273 9270 9376 9381
subst 9268 9270 9260 9271 9382
refl 9264
law 9384
subst 9267 9263 9260 9383 9385
+ 9250 1
+ 5 9377
= 9387 9388
spec 22 9232 5774
spec 9389 51 9390
subst 9259 9264 9261 9386 9391
subst 9259 9261 9234 9262 9392
refl 9255
law 9394
subst 9258 9254 9234 9393 9395
+ 9251 1
+ 51 9387
= 9397 9398
spec 7859 9233 7860
spec 9399 51 9400
subst 9253 9255 9235 9396 9401
s 9234
= 1 9252
+ 9234 0
s 9405
+ 9251 0
s 9407
= 9408 193
add0 9234
law 9410
refl 9406
law 9412
subst 9409 9405 9234 9411 9413
addS 9234 0
law 9415
subst 9253 9406 9403 9414 9416
refl 9244
law 9418
subst 9404 9244 9403 9417 9419
= 9241 193
= 9240 1
+ 1 9218
+ 1 9423
+ 51 9424
* 216 9425
+ 5 339
+ 5 9427
+ 51 9428
* 5992 9429
= 9430 1
+ 1 9229
+ 9425 9432
+ 5 9246
+ 9429 9434
= 9435 1
+ 9424 9432
+ 51 9437
+ 9428 9434
+ 51 9439
= 9440 216
= 9439 1
+ 9423 9432
+ 1 9443
+ 9427 9434
+ 5 9445
= 9446 8
= 9445 1
+ 9218 9432
+ 1 9449
+ 339 9434
+ 5 9451
= 9452 8
+ 339 8
+ 5 9290
= 9454 9455
spec 9297 1 9298
spec 9456 9229 9457
refl 9450
law 9459
subst 9453 9449 9231 9458 9460
+ 9427 1
= 9462 9455
spec 22 9218 5774
spec 9463 9432 9464
subst 9448 9450 9232 9461 9465
refl 9444
law 9467
subst 9447 9443 9232 9466 9468
+ 9428 1
+ 5 9462
= 9470 9471
spec 22 9423 5774
spec 9472 9432 9473
subst 9442 9444 9233 9469 9474
refl 9438
law 9476
subst 9441 9437 9233 9475 9477
+ 9429 1
+ 51 9470
= 9479 9480
spec 7859 9424 7860
spec 9481 9432 9482
subst 9436 9438 9234 9478 9483
* 51 9425
* 1 9425
+ 9485 9486
* 51 9429
* 5 9429
+ 9488 9489
= 9490 1
+ 9425 9486
+ 9429 9489
= 9493 9479
= 9489 1
* 1 9424
+ 52 9496
* 5 9428
+ 5825 9498
= 9499 1
+ 1 9496
+ 5 9498
= 9502 8
= 9498 1
* 1 9423
+ 9218 9505
* 5 9427
+ 339 9507
= 9508 9290
* 5 8
+ 339 59
= 9510 9511
spec 73 1 5879
spec 9512 9218 9513
refl 9506
law 9515
subst 9509 9505 9228 9514 9516
spec 9512 9423 9513
subst 9504 9506 9229 9517 9518
refl 9501
law 9520
subst 9503 9496 9229 9519 9521
+ 1 9498
= 9499 9523
refl 9497
law 9525
subst 9524 52 1 5887 9526
subst 9500 9501 9432 9522 9527
spec 5894 9424 5895
subst 9495 9497 9432 9528 9529
refl 9492
law 9531
subst 9494 9486 9432 9530 9532
+ 1 9489
= 9490 9534
= 9488 1
* 51 9424
+ 7983 9537
* 51 9428
+ 7983 9539
= 9540 1
+ 51 9537
+ 51 9539
= 9543 216
= 9539 1
* 51 9423
+ 55 9546
* 51 9427
+ 6300 9548
= 9549 1
+ 1 9546
+ 5 9548
= 9552 8
= 9548 1
* 51 9218
+ 55 9555
* 51 339
+ 6300 9557
= 9558 1
+ 1 9555
+ 5 9557
= 9561 8
spec 56 9218 984
refl 9560
law 9564
subst 9562 9555 9218 9563 9565
+ 1 9557
= 9558 9567
refl 9556
law 9569
subst 9568 55 1 6393 9570
subst 9559 9560 9423 9566 9571
spec 7282 1 7283
spec 7281 9218 9573
subst 9554 9556 9423 9572 9574
refl 9551
law 9576
subst 9553 9546 9423 9575 9577
+ 1 9548
= 9549 9579
refl 9547
law 9581
subst 9580 55 1 6393 9582
subst 9550 9551 9424 9578 9583
spec 7281 9423 9573
subst 9545 9547 9424 9584 9585
refl 9542
law 9587
subst 9544 9537 9424 9586 9588
+ 1 9539
= 9540 9590
refl 9538
law 9592
subst 9591 7983 51 7998 9593
subst 9541 9542 9425 9589 9594
spec 8005 9424 8006
subst 9536 9538 9425 9595 9596
refl 9487
law 9598
subst 9535 9485 9425 9597 9599
subst 9491 9492 9433 9533 9600
spec 5996 1 5997
spec 5995 9425 9602
subst 9431 9487 9433 9601 9603
subst 9431 9433 9234 9484 9604
* 216 9236
* 5992 9239
= 9607 5993
= 9239 1
* 216 216
* 5992 5992
= 9611 1
+ 216 9423
spec 7858 9423 8451
* 1 216
+ 8003 9615
* 51 5992
* 5 5992
+ 9617 9618
= 9619 1
+ 216 9615
+ 5992 9618
= 9622 7857
= 9618 1
+ 52 9218
+ 5825 339
+ 1 339
= 9626 9627
refl 9625
law 9629
subst 9628 52 1 5887 9630
spec 5894 1 5895
subst 9624 9625 9423 9631 9632
refl 9621
law 9634
subst 9623 9615 9423 9633 9635
+ 1 9618
= 9619 9637
= 9617 1
+ 7983 6300
= 9640 1
+ 51 55
+ 51 6300
= 9643 216
refl 9642
law 9645
subst 9644 55 1 6393 9646
+ 1 6300
= 9640 9648
refl 8004
law 9650
subst 9649 7983 51 7998 9651
subst 9641 9642 216 9647 9652
spec 8005 1 8006
subst 9639 8004 216 9653 9654
refl 9616
law 9656
subst 9638 8003 216 9655 9657
subst 9620 9621 9613 9636 9658
spec 5995 216 9602
subst 9612 9616 9613 9659 9660
subst 9612 9613 9425 9614 9661
* 216 193
* 5992 6
= 9664 5993
refl 9663
law 9666
subst 9665 193 216 8473 9667
* 1 6
= 9239 9669
refl 9236
law 9671
subst 9670 193 216 8473 9672
subst 9609 9663 9610 9668 9673
subst 9609 9610 9425 9662 9674
refl 9606
law 9676
subst 9608 9236 9425 9675 9677
* 1 9239
= 9240 9679
refl 9237
law 9681
subst 9680 193 216 8473 9682
subst 9422 9606 9426 9678 9683
subst 9422 9426 9234 9605 9684
refl 9238
law 9686
subst 9421 9237 9234 9685 9687
subst 9243 9403 9244 9420 9688
subst 9243 9244 9235 9402 9689
subst 9242 9238 9235 9690 9687
+ 51 216
+ 51 9423
* 9692 9693
+ 51 5992
+ 51 9427
* 9695 9696
= 9697 1
+ 1 9432
+ 51 9699
+ 9693 9700
+ 5 9434
+ 51 9702
+ 9696 9703
= 9704 1
+ 9423 9700
+ 51 9706
+ 9427 9703
+ 51 9708
= 9709 216
= 9708 1
+ 9218 9700
+ 1 9712
+ 339 9703
+ 5 9714
= 9715 8
= 9714 1
+ 9218 9699
+ 51 9718
+ 339 9702
+ 51 9720
= 9721 216
= 9720 1
spec 9456 9432 9457
subst 9723 9450 9232 9461 9724
refl 9719
law 9726
subst 9722 9718 9232 9725 9727
spec 9292 9699 9299
subst 9717 9719 9260 9728 9729
refl 9713
law 9731
subst 9716 9712 9260 9730 9732
spec 9463 9700 9464
subst 9711 9713 9261 9733 9734
subst 9711 9261 9234 9262 9735
refl 9707
law 9737
subst 9710 9706 9234 9736 9738
+ 9696 1
+ 51 9462
= 9740 9741
spec 7859 9423 7860
spec 9742 9700 9743
subst 9705 9707 9235 9739 9744
* 51 9693
* 216 9693
+ 9746 9747
* 51 9696
* 5992 9696
+ 9749 9750
= 9751 1
+ 9693 9747
+ 9696 9750
= 9754 9740
= 9750 1
+ 1 9228
+ 9693 9757
+ 5 9245
+ 9696 9759
= 9760 1
+ 9423 9757
+ 51 9762
+ 9427 9759
+ 51 9764
= 9765 216
= 9764 1
+ 9218 9757
+ 1 9768
+ 339 9759
+ 5 9770
= 9771 8
spec 9456 9228 9457
refl 9769
law 9774
subst 9772 9768 9432 9773 9775
spec 9463 9757 9464
subst 9767 9769 9699 9776 9777
refl 9763
law 9779
subst 9766 9762 9699 9778 9780
spec 9742 9757 9743
subst 9761 9763 9700 9781 9782
* 1 9693
+ 9746 9784
* 5 9696
+ 9749 9786
= 9787 1
+ 9693 9784
+ 9696 9786
= 9790 9740
= 9786 1
+ 52 9505
+ 5825 9507
= 9794 1
+ 1 9505
+ 5 9507
= 9797 8
refl 9796
law 9799
subst 9798 9505 9228 9514 9800
+ 1 9507
= 9794 9802
refl 9793
law 9804
subst 9803 52 1 5887 9805
subst 9795 9796 9757 9801 9806
spec 5894 9423 5895
subst 9792 9793 9757 9807 9808
refl 9789
law 9810
subst 9791 9784 9757 9809 9811
+ 1 9786
= 9787 9813
= 9749 1
+ 7983 9546
+ 7983 9548
= 9817 1
+ 51 9546
+ 51 9548
= 9820 216
refl 9819
law 9822
subst 9821 9546 9423 9575 9823
= 9817 9579
refl 9816
law 9826
subst 9825 7983 51 7998 9827
subst 9818 9819 9693 9824 9828
spec 8005 9423 8006
subst 9815 9816 9693 9829 9830
refl 9785
law 9832
subst 9814 9746 9693 9831 9833
subst 9788 9789 9758 9812 9834
spec 5995 9693 9602
subst 9756 9785 9758 9835 9836
subst 9756 9758 9700 9783 9837
refl 9753
law 9839
subst 9755 9747 9700 9838 9840
+ 1 9750
= 9751 9842
refl 9748
law 9844
subst 9843 9746 9693 9831 9845
subst 9752 9753 9701 9841 9846
* 9695 1
+ 55 5993
= 9848 9849
spec 5996 216 5997
spec 9850 9693 9851
subst 9698 9748 9701 9847 9852
subst 9698 9701 9235 9745 9853
* 193 1
s 9855
* 9692 9856
* 9695 9225
= 9858 9848
= 9225 1
+ 9423 51
+ 9427 51
= 9862 1
+ 51 9218
+ 1 9864
spec 7314 9218 7316
+ 9218 51
+ 1 9867
+ 339 51
+ 5 9869
= 9870 8
= 9290 9627
spec 15 9218 984
spec 9872 51 9873
refl 9868
law 9875
subst 9871 9867 9864 9874 9876
spec 9463 51 9464
subst 9863 9868 9865 9877 9878
subst 9863 9865 9693 9866 9879
s 9423
= 1 9862
+ 9423 0
s 9883
+ 9427 0
s 9885
= 9886 193
add0 9423
law 9888
refl 9884
law 9890
subst 9887 9883 9423 9889 9891
addS 9423 0
law 9893
subst 9863 9884 9881 9892 9894
refl 9861
law 9896
subst 9882 9861 9881 9895 9897
= 9225 193
= 9224 1
* 216 1
* 5992 5
= 9902 1
+ 55 9218
+ 6300 339
= 9905 9627
refl 9904
law 9907
subst 9906 55 1 6393 9908
spec 5995 1 9602
subst 9903 9904 9423 9909 9910
= 9224 64
refl 9855
law 9913
subst 9912 193 216 8473 9914
subst 9900 9901 9423 9911 9915
refl 9856
law 9917
subst 9899 9855 9423 9916 9918
subst 9860 9881 9861 9898 9919
subst 9860 9861 9693 9880 9920
refl 9857
law 9922
subst 9859 9856 9693 9921 9923
* 1 9225
= 9226 9925
s 193
= 9223 1
+ 216 51
+ 5992 51
= 9930 1
+ 51 8455
+ 51 8423
= 9933 216
refl 9932
law 9935
subst 9934 8455 216 8457 9936
spec 7858 51 8451
subst 9931 9932 9692 9937 9938
s 216
= 1 9930
+ 216 0
s 9942
+ 5992 0
s 9944
= 9945 193
add0 216
law 9947
refl 9943
law 9949
subst 9946 9942 216 9948 9950
addS 216 0
law 9952
subst 9931 9943 9940 9951 9953
refl 9929
law 9955
subst 9941 9929 9940 9954 9956
= 9223 193
refl 9927
law 9959
subst 9958 193 216 8473 9960
subst 9928 9940 9929 9957 9961
subst 9928 9929 9692 9939 9962
* 9927 9856
refl 9964
law 9965
subst 9926 9927 9692 9963 9966
subst 9227 9857 9694 9924 9967
subst 9227 9694 9235 9854 9968
subst 9227 9235 9238 9691 9969
subst 9221 193 5 9222 9970
mp 9214 9215 9971
intro 9972
mp 9211 984 9973
intro 9974
gen 9975
mp 196 9205 9976
intro 9977
dne 9978
intro 9979
gen 9980
mp 347 9203 9981
intro 9982
spec 198 1 984
spec 2555 1 2556
mp 229 9985 984
subst 1147 1 0 984 1235
mp 2469 9986 9987
intro 9988
mp 192 9984 9989
intro 9990
gen 9991
mp 338 9983 9992
intro 9993
imp 316 89
all 9995
= 4439 17
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 616 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
* 193 5
spec 300 10007 984
spec 10006 17 10008
imp 624 89
all 10010
imp 10011 89
spec 10010 1 984
imp 4446 624
* 381 1
+ 10015 5
= 10016 512
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 3368 10021
imp 10022 89
imp 10023 3754
all 10024
= 309 519
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 307 10030
imp 10031 89
= 519 318
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 307 10037
imp 10038 89
imp 10032 10039
all 10040
all 10041
spec 329 112 984
spec 10042 17 10043
spec 10025 5 10044
spec 10014 1 10045
mp 316 10046 984
mp 325 10013 10047
intro 10048
mp 10012 984 10049
intro 10050
gen 10051
mp 9996 10009 10052
intro 10053
dne 10054
gen 10055
gen 10056
gen 10057
mp 336 9994 10058
intro 10059
mp 315 984 4569
intro 10061
dne 10062
mp 307 984 10063
mp 313 984 984
intro 10065
intro 10066
mp 315 984 10067
intro 10068
dne 10069
spec 464 1 984
= 1 4582
subst 10072 309 127 984 4590
subst 2909 309 318 4591 10073
mp 319 10071 10074
intro 10075
mp 466 984 10076
intro 10077
gen 10078
mp 312 10070 10079
intro 10080
dne 10081
mp 322 10064 10082
intro 10083
intro 10084
gen 10085
gen 10086
gen 10087
gen 10088
mp 330 10060 10089
intro 10090
= 289 168
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 287 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 299 10101
all 10102
= 7 168
imp 10104 89
all 10105
imp 10106 89
+ 2933 5
= 10108 0
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
ind 299
+ 58 0
= 10120 0
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 220 10125
imp 10126 89
spec 10116 0 984
mp 220 984 8388
* 193 0
+ 10130 0
= 10131 0
spec 10122 0 984
* 6 0
+ 10134 0
= 10135 1
mul0 193
law 10137
add0 10130
law 10139
subst 10136 10130 0 10138 10140
mp 10132 10133 10141
intro 10142
mp 10124 10129 10143
intro 10144
mp 10127 10128 10145
intro 10146
mp 10118 10119 10147
+ 571 5
= 10149 283
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 7480 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
mp 293 984 984
intro 10160
intro 10161
mp 295 984 10162
intro 10163
dne 10164
+ 4621 5
= 10166 561
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 7570 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
= 6 283
imp 10177 89
s 168
+ 10179 1
= 10180 561
imp 10181 89
all 10182
imp 10183 89
+ 571 168
= 10185 283
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
imp 10184 10190
imp 10191 89
spec 10174 6 984
imp 8422 89
+ 1072 1
= 10195 5
imp 10196 89
all 10197
imp 10198 89
imp 10194 10199
imp 3072 10200
spec 210 6 984
spec 10201 283 10202
mp 3722 10203 984
mp 10178 10204 984
mp 10184 984 10205
+ 288 6
= 10207 168
spec 10187 1 984
+ 568 168
= 10210 1
s 289
s 4612
= 10213 193
refl 10212
law 10215
subst 10214 289 17 984 10216
addS 288 5
law 10218
subst 10211 10212 168 10217 10219
mp 10208 10209 10220
intro 10221
mp 10189 10206 10222
intro 10223
mp 10192 10193 10224
intro 10225
mp 10176 984 10226
intro 10227
+ 571 0
= 10229 283
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 2851 10234
imp 10235 89
spec 10174 0 984
spec 220 112 984
mp 2851 984 10238
* 283 193
+ 10240 0
= 10241 168
spec 10231 193 984
+ 5039 0
= 10244 1
+ 288 283
= 4883 1
+ 64 1
+ 64 168
= 10248 10249
= 1 561
= 1 168
refl 6
law 10253
subst 10252 6 283 984 10254
refl 283
law 10256
subst 10251 283 6 10255 10257
+ 58 6
refl 10259
law 10260
subst 10250 6 283 10258 10261
subst 10247 10207 168 10220 10262
mulS 283 1
law 10264
add0 10240
law 10266
subst 10245 10240 10246 10265 10267
subst 10245 10246 168 10263 10268
mp 10242 10243 10269
intro 10270
mp 10233 10239 10271
intro 10272
mp 10236 10237 10273
intro 10274
mp 10176 984 10275
intro 10276
mp 10178 10228 10277
intro 10278
dne 10279
mp 10176 984 10280
intro 10281
gen 10282
mp 292 10165 10283
intro 10284
dne 10285
intro 10286
mp 295 984 4772
intro 10288
dne 10289
mp 287 10287 10290
mp 10159 984 10291
intro 10292
gen 10293
mp 298 984 10294
intro 10295
dne 10296
intro 10297
gen 10298
mp 10103 10148 10299
gen 10300
mp 301 10091 10301
intro 10302
= 8 283
imp 10304 89
all 10305
imp 10306 89
imp 10307 268
imp 229 10308
all 10309
imp 10310 272
imp 10311 89
imp 10312 89
imp 229 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 280 10318
all 10319
= 8 0
imp 10321 89
all 10322
imp 10323 89
imp 10324 268
imp 229 10325
all 10326
imp 10327 200
imp 10328 89
imp 10329 89
imp 229 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
ind 280
= 59 168
imp 10337 89
all 10338
imp 10339 89
imp 10324 10340
imp 229 10341
all 10342
imp 102 89
imp 10343 10344
imp 10345 89
imp 10346 89
imp 220 10347
imp 10348 89
spec 10333 193 984
= 216 0
imp 10351 89
all 10352
imp 10353 89
spec 181 0 984
spec 2566 1 2567
spec 2565 0 10356
mp 229 10357 984
mp 10324 10358 984
mp 10354 10355 10359
intro 10360
dne 10361
intro 10362
intro 10363
gen 10364
mp 10343 984 10365
mp 102 10366 4421
intro 10367
mp 10346 10129 10368
intro 10369
mp 10349 10350 10370
intro 10371
mp 10335 10336 10372
= 8 561
imp 10374 89
all 10375
imp 10376 89
imp 10377 268
imp 229 10378
all 10379
imp 635 89
imp 10380 10381
imp 10382 89
imp 10383 89
imp 229 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
* 5 168
= 216 10390
imp 10391 89
all 10392
imp 10393 89
* 17 283
= 59 10395
imp 10396 89
all 10397
imp 10398 89
imp 10307 10399
imp 229 10400
all 10401
= 113 10390
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10402 10407
imp 10408 89
imp 10409 89
imp 10394 10410
imp 10411 89
spec 10387 9669 984
spec 236 1 984
spec 235 6 10414
mp 229 10415 984
spec 220 5 984
mp 2561 10416 10417
mp 10394 984 10418
imp 10252 89
= 70 112
imp 10421 89
all 10422
imp 10423 89
= 70 148
imp 10425 89
all 10426
imp 10427 89
imp 10424 10428
spec 249 1 984
spec 248 5 10430
spec 10429 168 10431
imp 363 416
imp 229 10433
spec 10434 1 984
mp 229 10435 984
spec 251 17 7688
spec 209 168 5145
mp 10307 10438 984
mp 10420 10439 984
mp 287 10437 10440
mp 264 10436 10441
mp 268 10432 10442
mp 10399 984 10443
intro 10444
= 64 10390
spec 10397 5 984
= 2532 10395
subst 1147 1 168 984 1235
* 1 283
= 288 10450
spec 66 168 984
spec 10451 5 10452
subst 10448 168 1 10449 10453
mp 10446 10447 10454
intro 10455
mp 10399 984 10456
intro 10457
mp 10420 10445 10458
intro 10459
dne 10460
intro 10461
intro 10462
gen 10463
mp 10402 984 10464
= 8 10390
imp 10466 89
all 10467
imp 10468 89
spec 3511 1 3512
spec 5303 9669 10470
mp 121 10471 984
spec 259 1 984
spec 258 6 10473
mp 2561 10474 10417
mp 10469 10472 10475
mp 10406 10465 10476
intro 10477
mp 10409 10419 10478
intro 10479
mp 10412 10413 10480
intro 10481
intro 10482
mp 121 984 984
intro 10484
intro 10485
mp 273 984 10486
intro 10487
dne 10488
mp 121 10483 10489
intro 10490
mp 271 984 984
intro 10492
intro 10493
mp 273 984 10494
intro 10495
dne 10496
mp 271 10491 10497
intro 10498
mp 274 984 984
intro 10500
intro 10501
mp 276 984 10502
intro 10503
dne 10504
mp 274 10499 10505
intro 10506
mp 276 984 3679
intro 10508
dne 10509
mp 229 10507 10510
intro 10511
mp 277 10512 984
mp 10389 984 10513
intro 10514
gen 10515
mp 279 984 10516
intro 10517
dne 10518
intro 10519
gen 10520
mp 10320 10373 10521
gen 10522
mp 282 10303 10523
intro 10524
+ 5828 1
= 10526 69
imp 10527 89
all 10528
imp 10529 89
= 25 5828
imp 10531 89
all 10532
imp 10533 89
= 113 6671
imp 10535 89
all 10536
imp 10537 89
+ 6671 1
= 10539 5
imp 10540 89
all 10541
imp 10542 89
imp 10543 121
imp 10538 10544
spec 5304 5825 5305
spec 10545 59 10546
= 5 5825
spec 5152 5825 5153
= 1 5828
refl 5825
law 10551
subst 10550 5825 5 5851 10552
mp 10548 10549 10553
mp 10534 10547 10554
= 10539 148
imp 10556 89
all 10557
imp 10558 89
imp 229 10559
imp 1063 10560
= 147 731
imp 10562 89
all 10563
imp 10564 89
imp 108 10565
imp 5355 10566
all 10567
= 2437 148
imp 10569 89
all 10570
imp 10571 89
imp 108 10572
imp 2899 10573
all 10574
all 10575
spec 157 5 984
spec 10576 5 10577
spec 10568 51 10578
spec 10561 1 10579
mp 3714 10580 3716
mp 229 10581 984
mp 10530 10555 10582
intro 10583
gen 10584
gen 10585
mp 260 10525 10586
intro 10587
+ 8425 1
= 10589 8423
imp 10590 89
all 10591
imp 10592 89
= 6549 18
imp 10594 89
all 10595
imp 10596 89
imp 10597 5301
all 10598
spec 166 5 984
spec 10599 1 10600
spec 164 51 10601
= 169 8423
imp 10603 89
all 10604
imp 10605 89
= 10589 168
imp 10607 89
all 10608
imp 10609 89
+ 6833 1
= 10611 283
imp 10612 89
all 10613
imp 10614 89
= 10611 5
imp 10616 89
all 10617
imp 10618 89
imp 3072 10619
imp 10615 10620
+ 6005 1
= 10622 17
imp 10623 89
all 10624
imp 10625 89
= 10622 5
imp 10627 89
all 10628
imp 10629 89
imp 108 10630
imp 10626 10631
all 10632
spec 125 8423 984
spec 10633 6 10634
spec 10621 8455 10635
= 8423 6
imp 8427 10619
spec 110 8423 984
spec 10638 6 10639
subst 10252 6 5992 8444 10254
subst 8427 5992 6 10641 8424
mp 10637 10640 10642
mp 10610 10636 10643
= 7 8423
imp 10645 89
all 10646
imp 10647 89
imp 186 3072
imp 2917 10649
spec 3784 193 3785
spec 10650 8455 10651
mp 173 10652 984
= 193 8455
imp 8454 186
spec 110 193 984
spec 10655 8455 10656
subst 8458 8455 216 8457 8471
subst 8454 216 8455 10658 8473
mp 10654 10657 10659
mp 10648 10653 10660
mp 10606 10644 10661
mp 10593 10602 10662
intro 10663
gen 10664
gen 10665
mp 253 10588 10666
intro 10667
= 1897 348
imp 10669 89
all 10670
imp 10671 89
* 112 64
= 10673 69
spec 10670 64 984
* 127 1812
= 10676 1
* 238 5
* 731 17
= 10679 2532
refl 10678
law 10681
subst 10680 238 17 984 10682
= 1 10679
spec 7187 1 7188
spec 6716 5 10685
subst 10684 10678 10673 10686 10682
subst 10677 10678 69 10683 10687
mp 10674 10675 10688
intro 10689
mp 10672 984 10690
intro 10691
gen 10692
mp 241 984 10693
intro 10694
dne 10695
intro 10696
gen 10697
gen 10698
gen 10699
mp 250 10668 10700
intro 10701
+ 7983 1
= 10703 69
imp 10704 89
all 10705
imp 10706 89
= 216 7983
imp 10708 89
all 10709
imp 10710 89
= 10703 5
imp 10712 89
all 10713
imp 10714 89
imp 10715 229
imp 10711 10716
spec 2566 7983 2567
spec 10717 59 10718
= 51 7983
= 51 1
imp 10721 229
spec 110 51 984
spec 10722 7983 10723
= 1 7983
refl 7983
law 10726
subst 10725 7983 51 7998 10727
mp 10720 10724 10728
mp 10711 10719 10729
= 10703 148
imp 10731 89
all 10732
imp 10733 89
imp 229 10734
imp 493 10735
= 5367 731
imp 10737 89
all 10738
imp 10739 89
imp 108 10740
imp 359 10741
all 10742
spec 5382 5 5383
spec 10743 51 10744
spec 10736 1 10745
mp 225 10746 984
mp 229 10747 984
mp 10707 10730 10748
intro 10749
intro 10750
gen 10751
gen 10752
mp 237 10702 10753
intro 10754
gen 2574
mp 221 10755 10756
intro 10757
spec 3784 1 3785
spec 7457 5 10759
spec 4163 1 4164
mp 108 10761 984
mp 187 10762 984
mp 186 10760 10763
mp 204 10764 984
mp 3770 3771 10765
intro 10766
dne 10767
intro 10768
intro 10769
gen 10770
gen 10771
mp 215 10758 10772
intro 10773
mp 192 9984 984
= 562 112
imp 10776 89
all 10777
imp 10778 89
spec 10777 1 984
+ 561 5
= 10781 1
= 1 133
refl 135
law 10784
subst 10783 135 17 984 10785
subst 2584 17 135 10786 2586
= 10781 128
+ 51 3518
+ 112 193
+ 127 6
= 1 10791
= 10791 1
+ 112 216
+ 127 5992
= 10795 1
+ 51 113
+ 51 3305
= 10798 216
spec 6230 1 6231
refl 10797
law 10801
subst 10799 113 3518 10800 10802
+ 127 216
+ 51 128
= 10804 10805
spec 6242 51 6243
spec 10806 1 10807
subst 10796 10797 10789 10803 10808
= 10791 128
refl 10790
law 10811
subst 10810 193 216 8473 10812
subst 10793 10794 10789 10809 10813
subst 10792 10790 10789 10814 10812
+ 6626 1
+ 5974 5
= 10817 1
+ 5974 1
= 10819 10805
spec 7859 112 7860
spec 10820 1 10821
subst 10818 10797 10789 10803 10822
= 10781 13
refl 665
law 10825
subst 10824 283 6626 6851 10826
subst 10782 10816 10789 10823 10827
subst 10782 10789 10790 10815 10828
subst 10788 193 5 9222 10829
subst 10782 135 17 10787 10830
mp 7452 10780 10831
intro 10832
mp 10779 984 10833
intro 10834
gen 10835
mp 196 10775 10836
intro 10837
dne 10838
mp 7455 984 10839
intro 10840
= 112 113
= 1 6837
refl 8430
law 10844
subst 10843 8430 17 8841 10845
subst 10842 0 1 9987 10846
subst 2674 25 5 984 10847
mp 37 984 10848
intro 10849
dne 10850
mp 7455 984 10851
intro 10852
mp 192 10841 10853
intro 10854
dne 10855
mp 7455 984 10856
intro 10857
gen 10858
mp 107 984 10859
intro 10860
dne 10861
intro 10862
intro 10863
gen 10864
gen 10865
mp 211 10774 10866
intro 10867
imp 186 89
= 8 168
imp 10870 89
all 10871
imp 10872 89
imp 10869 10873
all 10874
imp 206 10875
all 10876
imp 97 89
imp 10878 10324
all 10879
ind 206
mp 97 984 2573
intro 10882
dne 10883
intro 10884
gen 10885
mp 10880 10881 10886
= 25 283
imp 10888 89
all 10889
imp 10890 89
spec 175 1 984
spec 174 17 10892
imp 10381 363
spec 10894 1 984
imp 635 2878
spec 175 17 984
spec 10896 1 10897
mp 121 10898 984
subst 2855 193 5 9222 10899
mp 7455 984 10900
intro 10901
mp 272 10895 10902
mp 264 10893 10903
subst 10377 193 5 9222 10904
mp 10891 984 10905
intro 10906
gen 10907
mp 196 10775 10908
intro 10909
dne 10910
mp 10873 984 10911
intro 10912
spec 97 6 984
subst 10307 0 1 9987 10914
mp 10873 984 10915
intro 10916
mp 192 10913 10917
intro 10918
dne 10919
intro 10920
gen 10921
intro 10922
gen 10923
mp 10877 10887 10924
mp 207 10868 10925
intro 10926
= 193 0
imp 10928 89
= 6 193
imp 10930 89
all 10931
imp 10932 89
imp 10929 10933
imp 198 10934
all 10935
= 0 0
imp 10937 89
= 0 193
imp 10939 89
all 10940
imp 10941 89
imp 10938 10942
ind 198
mp 10937 984 2478
intro 10945
dne 10946
intro 10947
mp 10943 10944 10948
= 193 193
spec 10931 1 984
refl 193
law 10952
mp 10950 10951 10953
intro 10954
intro 10955
intro 10956
gen 10957
mp 10936 10949 10958
mp 199 10927 10959
intro 10960
mp 186 10760 984
spec 110 1 984
spec 109 5 10963
subst 4194 5 1 984 4196
mp 1147 10964 10965
mp 204 10962 10966
mp 3770 3771 10967
intro 10968
intro 10969
gen 10970
gen 10971
mp 190 10961 10972
intro 10973
nz 1
law 10975
+ 5 193
= 10977 8428
+ 1 6
= 10979 2498
= 6 0
imp 10980 10981
+ 1 168
= 10983 13
= 168 5
imp 10984 10985
all 10986
spec 46 193 984
spec 10987 0 10988
spec 10982 5 10989
+ 17 6
= 10991 1
= 1 8430
refl 8428
law 10994
subst 10993 8428 5 8434 10995
subst 8406 5 8428 10996 984
+ 17 5992
= 10998 1
+ 17 216
= 11000 8416
spec 6083 51 6084
spec 11001 1 11002
subst 10999 7313 8403 8414 11003
= 10991 25
refl 10977
law 11006
subst 11005 193 216 8473 11007
subst 10992 7312 8403 11004 11008
subst 10992 8403 7 8449 11009
subst 10992 7 8428 10997 11010
mp 10978 10990 11011
mp 10928 10976 11012
mp 89 984 11013
intro 11014
gen 11015
mp 179 984 11016
intro 11017
dne 11018
intro 11019
gen 11020
mp 182 10974 11021
intro 11022
spec 2915 1 984
+ 283 5
= 11025 193
= 1 135
refl 25
law 11028
subst 11027 25 5 984 11029
subst 4194 5 25 11030 4196
= 11025 1
+ 51 42
s 25
s 135
= 1 11035
= 11035 1
+ 42 51
+ 5 112
+ 11039 51
= 11040 1
+ 1 8407
spec 7314 17 7316
+ 1 8425
+ 5 6833
= 11045 8
refl 11044
law 11047
subst 11046 8425 8407 8836 11048
+ 11039 1
= 11050 6081
spec 22 17 5774
spec 11051 51 11052
subst 11041 11044 11042 11049 11053
subst 11041 11042 11033 11043 11054
s 42
= 1 11040
+ 42 0
s 11058
+ 11039 0
s 11060
= 11061 193
add0 42
law 11063
refl 11059
law 11065
subst 11062 11058 42 11064 11066
addS 42 0
law 11068
subst 11041 11059 11056 11067 11069
refl 11038
law 11071
subst 11057 11038 11056 11070 11072
= 11035 193
spec 3519 1 3520
refl 11034
law 11076
subst 11074 25 42 11075 11077
subst 11037 11056 11038 11073 11078
subst 11037 11038 11033 11055 11079
subst 11036 11034 11033 11080 11077
+ 6626 5
= 11082 1
+ 51 135
= 11084 216
refl 8416
law 11086
subst 11085 25 42 11075 11087
= 10816 10797
spec 7859 17 7860
spec 11089 1 11090
subst 11083 8416 11033 11088 11091
= 11025 13
refl 169
law 11094
subst 11093 168 8407 8851 11095
subst 11032 8415 11033 11092 11096
subst 11032 11033 11034 11081 11097
subst 11026 25 5 11031 11098
mp 170 11024 11099
intro 11100
mp 2917 984 11101
intro 11102
gen 11103
mp 107 984 11104
intro 11105
dne 11106
intro 11107
gen 11108
gen 11109
mp 176 11023 11110
intro 11111
spec 130 1 984
+ 113 5
= 11114 18
= 6549 113
= 3305 112
imp 11116 11117
= 3129 8
= 3128 5
imp 11119 11120
all 11121
spec 40 113 984
spec 11122 17 11123
spec 11118 5 11124
+ 3305 17
= 11126 1
+ 1 11039
+ 133 5
= 1 11129
= 11129 1
+ 17 127
+ 11132 5
= 11133 1
+ 5 3518
spec 32 112 6099
+ 17 3305
= 11137 25
refl 6081
law 11139
subst 11138 113 3518 10800 11140
+ 11132 1
+ 17 128
= 11142 11143
spec 5731 112 5732
spec 11144 1 11145
subst 11134 6081 11135 11141 11146
subst 11134 11135 11128 11136 11147
= 11129 13
spec 6230 5 6231
refl 159
law 11151
subst 11149 135 11039 11150 11152
subst 11131 11050 11128 11148 11153
subst 11130 159 11128 11154 11152
+ 3518 5
+ 5 127
+ 11157 17
= 11158 1
+ 1 135
+ 5 133
= 11161 8
refl 11160
law 11163
subst 11162 135 11039 11150 11164
+ 11157 1
= 11166 6251
spec 22 112 5774
spec 11167 5 11168
subst 11159 11160 11128 11165 11169
= 11126 42
refl 11114
law 11172
subst 11171 113 3518 10800 11173
subst 11127 11156 11128 11170 11174
subst 11127 11128 159 11155 11175
subst 11127 159 18 984 11176
mp 11115 11125 11177
mp 114 11113 11178
intro 11179
mp 132 984 11180
intro 11181
gen 11182
mp 162 984 11183
intro 11184
dne 11185
intro 11186
gen 11187
gen 11188
gen 11189
mp 167 11112 11190
intro 11191
= 2331 146
imp 11193 89
all 11194
imp 11195 89
* 512 127
+ 11197 1
= 11198 2330
imp 11199 89
all 11200
imp 11201 89
+ 1810 1897
+ 2330 11203
= 11204 146
spec 11200 11203 984
+ 915 64
+ 11197 11207
= 11208 2486
= 1 5615
refl 475
law 11211
subst 11210 475 127 984 11212
subst 3038 127 475 11213 3040
* 5615 5
+ 915 11215
+ 11197 11216
* 5615 1
= 11217 11218
= 1 3305
refl 113
law 11221
subst 11220 113 17 984 11222
subst 2584 17 113 11223 2586
= 11217 1
+ 1810 6597
+ 3101 11226
+ 64 11227
* 475 113
* 5615 3305
= 1 11230
= 11230 1
+ 5 364
* 11233 3518
+ 17 512
* 11235 11157
= 11236 1
+ 64 1810
+ 3101 6597
+ 11238 11239
+ 1812 915
* 127 512
+ 5674 11242
+ 11241 11243
= 11244 1
+ 1810 11239
+ 64 11246
+ 915 11243
+ 1812 11248
= 11249 6500
+ 915 5701
+ 5674 7844
= 11251 11252
spec 8895 3101 8896
spec 11253 6597 11254
refl 11247
law 11256
subst 11250 11246 11227 11255 11257
+ 11241 1
+ 1812 7844
= 11259 11260
spec 6617 1810 6618
spec 11261 11239 11262
subst 11245 11247 11228 11258 11263
* 5 3518
* 364 3518
+ 11265 11266
* 17 11157
* 512 11157
+ 11268 11269
= 11270 1
+ 11238 11266
+ 11241 11269
= 11273 11259
= 11269 1
+ 5989 2330
+ 2383 11197
= 11277 1
+ 3101 2330
+ 5674 11197
= 11280 5701
spec 6317 112 6318
refl 11279
law 11283
subst 11281 2330 6597 11282 11284
+ 1 11197
= 11277 11286
refl 11276
law 11288
subst 11287 5989 3101 6319 11289
subst 11278 11279 11239 11285 11290
* 512 8
+ 2383 6316
= 11292 11293
* 519 8
+ 2695 9039
= 11295 11296
all 11297
spec 74 364 984
spec 11298 1 11299
spec 11294 112 11300
subst 11275 11276 11239 11291 11301
refl 11272
law 11303
subst 11274 11266 11239 11302 11304
+ 1 11269
= 11270 11306
= 11268 1
+ 59 1810
+ 69 915
= 11310 8715
refl 11309
law 11312
subst 11311 59 64 7903 11313
spec 5842 1 5843
spec 72 112 11315
subst 11308 11309 11238 11314 11316
refl 11267
law 11318
subst 11307 11265 11238 11317 11319
subst 11271 11272 11240 11305 11320
* 11235 1
+ 70 6316
= 11322 11323
* 135 1
+ 238 59
= 11325 11326
all 11327
spec 80 5 984
spec 11328 364 11329
spec 11324 3518 11330
subst 11237 11267 11240 11321 11331
subst 11237 11240 11228 11264 11332
* 11233 113
* 11235 3305
= 11335 11322
refl 11334
law 11337
subst 11336 113 3518 10800 11338
* 1 3305
= 11230 11340
spec 5936 5 5937
refl 11229
law 11343
subst 11341 475 11233 11342 11344
subst 11232 11334 11234 11339 11345
subst 11232 11234 11228 11333 11346
subst 11231 11229 11228 11347 11344
+ 3101 1810
+ 64 11349
+ 6597 11350
+ 5674 915
+ 1812 11352
+ 11242 11353
= 11354 1
+ 6597 11349
+ 64 11356
+ 11242 11352
+ 1812 11358
= 11359 6500
= 11358 1
+ 6597 1810
+ 3101 11362
+ 11242 915
+ 5674 11364
= 11365 5701
+ 11242 1
+ 1 11242
= 11367 11368
spec 15 6597 984
spec 11369 1810 11370
refl 11363
law 11372
subst 11366 11362 11226 11371 11373
+ 11242 5701
+ 5674 11367
= 11375 11376
* 364 519
+ 11378 8
+ 11378 1
+ 5 11380
= 11379 11381
all 11382
spec 34 6597 984
spec 11383 3101 11384
spec 11377 1810 11385
subst 11361 11363 11227 11374 11386
refl 11357
law 11388
subst 11360 11356 11227 11387 11389
+ 11242 6500
+ 1812 11367
= 11391 11392
spec 11383 64 11384
spec 11393 11349 11394
subst 11355 11357 11228 11390 11395
* 475 1
+ 1810 11397
+ 6597 11398
+ 11242 11216
= 11400 11367
= 11216 1
+ 64 3101
+ 1810 11403
+ 1812 5674
+ 915 11405
= 11406 1
+ 1810 3101
+ 64 11408
+ 915 5674
+ 1812 11410
= 11411 6500
spec 8716 3101 8717
refl 11409
law 11414
subst 11412 11408 11349 11413 11415
+ 915 6500
= 11417 11260
spec 8895 64 8896
spec 11418 3101 11419
subst 11407 11409 11350 11416 11420
= 11216 7844
= 11215 1
* 11233 1
* 11235 5
= 11425 1
+ 59 5989
+ 69 2383
= 11428 1
+ 64 5989
+ 1812 2383
= 11431 6500
refl 11430
law 11433
subst 11432 5989 3101 6319 11434
= 11428 6323
refl 11427
law 11437
subst 11436 59 64 7903 11438
subst 11429 11430 11403 11435 11439
spec 11324 1 11330
subst 11426 11427 11403 11440 11441
= 11215 64
refl 11397
law 11444
subst 11443 475 11233 11342 11445
subst 11423 11424 11403 11442 11446
refl 11398
law 11448
subst 11422 11397 11403 11447 11449
subst 11402 11404 11350 11421 11450
refl 11399
law 11452
subst 11401 11398 11350 11451 11453
+ 1 11216
= 11217 11455
+ 2330 11398
refl 11457
law 11458
subst 11456 2330 6597 11282 11459
subst 11225 11399 11351 11454 11460
subst 11225 11351 11228 11396 11461
subst 11225 11228 11229 11348 11462
subst 11219 113 17 11224 11463
subst 11209 475 127 11214 11464
mp 11205 11206 11465
intro 11466
mp 11202 984 11467
intro 11468
gen 11469
mp 116 984 11470
intro 11471
dne 11472
mp 11196 984 11473
intro 11474
gen 11475
mp 131 984 11476
intro 11477
dne 11478
intro 11479
intro 11480
gen 11481
gen 11482
gen 11483
gen 11484
mp 158 11192 11485
intro 11486
+ 364 112
+ 11488 1
= 11489 133
imp 11490 89
all 11491
imp 11492 89
+ 512 127
+ 11494 1
= 11495 11488
imp 11496 89
all 11497
imp 11498 89
+ 11488 8
= 11500 133
spec 11497 8 984
+ 11494 18
= 11503 3518
+ 5615 1
= 11503 11505
= 11503 1
+ 112 364
+ 5 11508
+ 1 11509
+ 475 113
+ 5615 3305
= 1 11512
= 11512 1
+ 11233 3518
+ 11235 11157
= 11516 1
+ 1 11508
+ 5 11518
spec 32 11508 6099
+ 364 3518
+ 5 11521
+ 512 11157
+ 17 11523
= 11524 25
= 11523 1
+ 1 11488
+ 5 11494
= 11528 8
spec 5936 112 5937
refl 11527
law 11531
subst 11529 11488 11508 11530 11532
+ 512 8
+ 5 2900
= 11534 11535
+ 519 8
+ 5 2017
= 11537 11538
all 11539
spec 34 364 984
spec 11540 1 11541
spec 11536 112 11542
subst 11526 11527 11518 11533 11543
refl 11522
law 11545
subst 11525 11521 11518 11544 11546
+ 11235 1
+ 17 2900
= 11548 11549
spec 5731 364 5732
spec 11550 3518 11551
subst 11517 11522 11519 11547 11552
subst 11517 11519 11510 11520 11553
+ 11233 113
+ 11235 3305
= 11556 11548
refl 11555
law 11558
subst 11557 113 3518 10800 11559
+ 1 3305
= 11512 11561
refl 11511
law 11563
subst 11562 475 11233 11342 11564
subst 11514 11555 11515 11560 11565
subst 11514 11515 11510 11554 11566
subst 11513 11511 11510 11567 11564
+ 11508 13
+ 127 512
+ 11570 5783
= 11571 1
+ 1 11233
+ 112 11573
+ 5 11235
+ 127 11575
= 11576 1
+ 112 11233
+ 1 11578
+ 127 11235
+ 5 11580
= 11581 8
+ 127 25
= 11583 11143
spec 6242 5 6243
spec 11584 364 11585
refl 11579
law 11587
subst 11582 11578 11509 11586 11588
spec 6252 11233 6253
subst 11577 11579 11510 11589 11590
+ 364 13
+ 112 11592
+ 512 5783
+ 127 11594
= 11595 128
= 11594 1
+ 1 475
+ 5 5615
= 11599 8
refl 11598
law 11601
subst 11600 475 11233 11342 11602
spec 11536 5 11542
subst 11597 11598 11573 11603 11604
refl 11593
law 11606
subst 11596 11592 11573 11605 11607
+ 11570 1
+ 127 2900
= 11609 11610
+ 475 1
= 11612 6239
all 11613
spec 23 112 984
spec 11614 364 11615
spec 11611 13 11616
subst 11572 11593 11574 11608 11617
subst 11572 11574 11510 11591 11618
+ 11508 8
+ 11570 18
= 11621 11609
refl 11620
law 11623
subst 11622 8 13 6041 11624
+ 1 18
= 11503 11626
refl 11500
law 11628
subst 11627 11488 11508 11530 11629
subst 11507 11620 11569 11625 11630
subst 11507 11569 11510 11619 11631
subst 11507 11510 11511 11568 11632
subst 11506 113 17 11224 11633
subst 11504 475 127 11214 11634
mp 11501 11502 11635
intro 11636
mp 11499 984 11637
intro 11638
gen 11639
mp 116 984 11640
intro 11641
dne 11642
mp 11493 984 11643
intro 11644
gen 11645
mp 131 984 11646
intro 11647
dne 11648
intro 11649
intro 11650
gen 11651
gen 11652
gen 11653
gen 11654
mp 145 11487 11655
intro 11656
= 6250 17
spec 2897 8 984
+ 364 18
= 11660 1
= 11660 13
= 1 3128
subst 11663 3305 112 984 3312
subst 1926 112 3305 11664 2066
+ 1 11157
+ 3128 5
= 1 11667
= 11667 1
+ 3515 5
= 11670 1
+ 5 3025
spec 32 127 6099
+ 17 475
= 11674 25
spec 6006 1 6007
refl 6251
law 11677
subst 11675 128 3025 11676 11678
+ 3515 1
+ 17 2895
= 11680 11681
spec 5731 127 5732
spec 11682 1 11683
subst 11671 6251 11672 11679 11684
subst 11671 11672 11666 11673 11685
= 11667 13
spec 6006 5 6007
refl 6549
law 11689
subst 11687 3305 11157 11688 11690
subst 11669 11166 11666 11686 11691
subst 11668 6549 11666 11692 11690
+ 127 13
+ 364 5783
= 11695 1
+ 5 3128
= 11697 8
refl 11561
law 11699
subst 11698 3305 11157 11688 11700
all 11536
spec 34 127 984
spec 11702 1 11703
spec 6241 5 11704
subst 11696 11561 11666 11701 11705
= 11660 2895
refl 6250
law 11708
subst 11707 8 13 6041 11709
subst 11661 11694 11666 11706 11710
subst 11661 11666 6549 11693 11711
subst 11662 3305 112 11665 11712
subst 11661 113 17 11224 11713
mp 11658 11659 11714
intro 11715
mp 2899 984 11716
intro 11717
gen 11718
mp 116 984 11719
intro 11720
dne 11721
mp 5301 984 11722
intro 11723
gen 11724
mp 116 984 11725
intro 11726
dne 11727
intro 11728
intro 11729
gen 11730
gen 11731
gen 11732
mp 126 11657 11733
intro 11734
= 8428 1
spec 106 0 984
= 8430 1
subst 11738 5 1 984 8434
mp 11736 11737 11739
intro 11740
intro 11741
gen 11742
gen 11743
mp 111 11735 11744
intro 11745
= 8455 193
spec 100 51 984
= 1 6
subst 11749 193 216 8473 10953
subst 8459 216 193 11750 8457
mp 11747 11748 11751
intro 11752
gen 11753
mp 103 11746 11754
intro 11755
spec 95 1 984
spec 3 1 984
mp 3 11757 11758
intro 11759
gen 11760
mp 98 11756 11761
intro 11762
= 2498 1
spec 90 0 984
mp 11764 11765 8463
intro 11766
gen 11767
mp 93 11763 11768
intro 11769
* 69 193
* 5 193
* 17 11772
= 11771 11773
imp 84 11774
all 11775
* 59 0
* 1 0
* 5 11778
= 11777 11779
ind 84
* 69 0
= 11782 1
* 5 0
* 17 0
= 11785 70
= 1 11784
mul0 1
law 11788
refl 11778
law 11790
subst 11787 11778 0 11789 11791
refl 11784
law 11793
subst 11786 0 11778 11792 11794
= 1 11785
mul0 5
law 11797
subst 11796 11784 0 11798 11794
subst 2469 11784 11779 11795 11799
mul0 59
law 11801
subst 11783 0 11779 11800 11802
mp 11780 11781 11803
* 348 6
= 11805 1
+ 82 69
* 348 5
+ 11808 348
= 11809 1
+ 83 69
+ 9145 348
= 11812 1
+ 59 5
* 17 11814
+ 69 17
* 112 11816
= 11817 238
* 17 6
= 1 11819
mulS 5 1
law 11821
refl 11772
law 11823
subst 11820 11772 11814 11822 11824
refl 11815
law 11826
subst 11818 11814 11772 11825 11827
= 1 11817
* 112 788
+ 9145 238
= 11830 11831
spec 6684 59 6685
spec 11832 5 11833
subst 11829 11815 11811 11834 11827
subst 11813 11815 11773 11828 11835
= 11809 8208
refl 11807
law 11838
subst 11837 82 83 984 11839
subst 11810 11811 11773 11836 11840
mulS 69 1
law 11842
subst 11806 11807 11773 11841 11843
intro 11844
gen 11845
mp 11776 11804 11846
gen 11847
gen 11848
mp 87 11770 11849
intro 11850
+ 112 17
* 11852 5
= 11853 1
* 1 18
* 5 11852
= 11856 1
+ 2532 64
+ 1810 1812
= 11859 1
+ 70 64
+ 148 1812
= 11862 770
spec 66 1 984
spec 65 5 11864
refl 11861
law 11866
subst 11863 64 59 11865 11867
+ 1 1812
= 11859 11869
spec 65 17 11864
refl 11858
law 11872
subst 11870 2532 70 11871 11873
subst 11860 11861 77 11868 11874
* 5 113
+ 1810 59
= 11876 11877
spec 73 17 5879
spec 11878 5 11879
subst 11857 11858 77 11875 11880
* 11852 1
* 1 11852
= 11882 11883
spec 66 18 984
spec 11884 1 11885
subst 11854 11855 77 11881 11886
gen 11887
gen 11888
gen 11889
mp 81 11851 11890
intro 11891
* 17 10977
* 17 193
+ 69 11894
= 11893 11895
imp 72 11896
all 11897
* 5 2498
+ 59 11784
= 11899 11900
ind 72
* 17 8428
= 11903 1
= 69 1
+ 59 0
+ 69 0
= 11907 788
refl 11906
law 11909
subst 11908 0 11784 11799 11910
= 1 11907
add0 59
law 11913
subst 11912 11906 59 11914 11910
subst 11905 11906 11900 11911 11915
= 11903 70
refl 11899
law 11918
subst 11917 2498 1 8463 11919
subst 11904 59 11900 11916 11920
mp 11901 11902 11921
* 112 10991
= 11923 1
* 17 9
s 18
* 112 11926
= 11927 1
+ 68 17
* 112 18
+ 11930 112
= 11931 1
+ 71 17
+ 348 148
+ 11934 112
= 11935 1
+ 70 17
+ 69 11937
+ 148 112
+ 348 11939
= 11940 757
* 112 6
= 1 11942
mulS 17 1
law 11944
refl 11894
law 11946
subst 11943 11894 11937 11945 11947
refl 11938
law 11949
subst 11941 11937 11894 11948 11950
+ 11934 1
+ 348 770
= 11952 11953
+ 2640 1
+ 721 8
= 11955 11956
all 11957
spec 23 69 984
spec 11958 70 11959
spec 11954 17 11960
subst 11936 11938 11895 11951 11961
= 11931 3518
refl 11929
law 11964
subst 11963 68 71 984 11965
subst 11932 11933 11895 11962 11966
mulS 17 8
law 11968
subst 11928 11929 11895 11967 11969
= 11923 238
addS 5 1
law 11972
refl 11893
law 11974
subst 11971 10977 9 11973 11975
subst 11924 11925 11895 11970 11976
intro 11977
gen 11978
mp 11898 11922 11979
gen 11980
gen 11981
mp 75 11892 11982
intro 11983
= 11772 10007
imp 65 11985
all 11986
= 11778 48
ind 65
= 11784 1
subst 11990 0 48 2528 11789
mp 11988 11989 11991
= 11819 1
= 11816 1
+ 64 5
* 6 17
= 1 11996
spec 62 1 984
spec 61 5 11998
refl 10007
law 12000
subst 11997 10007 11995 11999 12001
= 11816 42
refl 11814
law 12004
subst 12003 59 64 984 12005
subst 11994 11995 10007 12002 12006
subst 11993 11814 10007 12007 11822
intro 12008
gen 12009
mp 11987 11992 12010
gen 12011
mp 67 11984 12012
intro 12013
* 6 193
+ 11772 193
= 12015 12016
imp 61 12017
all 12018
+ 11778 0
= 10130 12020
ind 61
= 10134 1
+ 11784 0
= 1 12024
add0 11778
law 12026
refl 12020
law 12028
subst 12025 12020 11778 12027 12029
subst 2469 11778 12020 12030 11792
subst 12023 0 12020 12031 10138
mp 12021 12022 12032
* 168 6
= 12034 1
+ 2930 168
= 12036 1
+ 60 6
+ 69 5
+ 12039 168
= 12040 1
+ 60 5
s 12042
+ 12039 17
s 12044
= 12045 1
+ 11814 1
s 12047
+ 11816 5
s 12049
= 12050 1
+ 11814 193
+ 11816 6
= 12053 10979
refl 12052
law 12055
subst 12054 11814 11772 11825 12056
= 1 12053
addS 11814 1
law 12059
subst 12058 12052 12048 12060 12056
subst 12051 12052 12016 12057 12061
= 12045 193
+ 12039 1
+ 788 5
= 12064 12065
+ 445 1
+ 757 5
= 12067 12068
all 12069
spec 29 59 984
spec 12070 1 12071
spec 12066 5 12072
refl 12043
law 12074
subst 12063 12042 12047 12073 12075
subst 12046 12048 12016 12062 12076
addS 60 5
law 12078
subst 12041 12043 12016 12077 12079
= 12036 10983
subst 12081 58 60 984 10261
subst 12037 12038 12016 12080 12082
mulS 6 1
law 12084
subst 12035 10259 12016 12083 12085
intro 12086
gen 12087
mp 12019 12033 12088
gen 12089
mp 63 12014 12090
intro 12091
* 51 193
= 12093 193
imp 56 12094
all 12095
* 51 0
= 12097 0
ind 56
mul0 51
law 12100
mp 12098 12099 12101
* 51 6
= 12103 1
+ 55 51
+ 6300 51
= 12106 1
+ 55 0
s 12108
+ 6300 0
s 12110
= 12111 1
s 55
s 6300
= 12114 193
refl 12113
law 12116
subst 12115 55 1 984 12117
= 12111 193
add0 55
law 12120
refl 12109
law 12122
subst 12119 12108 55 12121 12123
subst 12112 12113 193 12118 12124
addS 55 0
law 12126
subst 12107 12109 193 12125 12127
mulS 51 1
law 12129
subst 12104 12105 193 12128 12130
intro 12131
gen 12132
mp 12096 12102 12133
mp 57 12092 12134
intro 12135
= 5825 1
+ 11778 1
+ 11784 5
= 12139 1
= 12139 13
refl 12138
law 12142
subst 12141 11778 0 11789 12143
subst 12140 2 1 11758 12144
mulS 1 0
law 12146
subst 12137 12138 1 12145 12147
gen 12148
mp 54 12136 12149
intro 12150
* 0 193
= 12152 0
imp 49 12153
all 12154
* 0 0
= 12156 0
ind 49
mul0 0
law 12159
mp 12157 12158 12160
* 0 6
= 12162 1
+ 48 0
+ 2516 0
= 12165 1
add0 48
law 12167
subst 12166 48 0 984 12168
mulS 0 1
law 12170
subst 12163 12164 0 12169 12171
intro 12172
gen 12173
mp 12155 12161 12174
mp 50 12151 12175
intro 12176
= 113 25
imp 12178 1471
= 128 8
= 127 5
imp 12180 12181
all 12182
spec 40 17 984
spec 12183 5 12184
spec 12179 1 12185
= 135 1
= 11039 1
spec 14 5 8456
subst 12188 13 8 12189 984
subst 12187 42 8 12190 11075
mp 36 12186 12191
intro 12192
gen 12193
gen 12194
gen 12195
mp 47 12177 12196
intro 12197
+ 17 193
= 12199 10977
imp 12200 37
imp 38 12201
all 12202
= 8428 2498
imp 12204 104
ind 38
subst 11738 2498 1 8463 984
subst 738 8428 1 12207 10996
intro 12208
mp 12205 12206 12209
= 11034 9
inj 25 8
law 12212
+ 112 6
= 12214 1
subst 12215 10977 9 11973 984
= 1 12214
addS 17 1
law 12218
refl 12199
law 12220
subst 12217 12199 11034 12219 12221
subst 11037 12199 9 12216 12222
mp 12211 12213 12223
mp 36 984 12224
intro 12225
intro 12226
gen 12227
mp 12203 12210 12228
gen 12229
gen 12230
mp 41 12198 12231
intro 12232
+ 112 18
= 12234 1
+ 11852 5
= 12236 1
+ 5783 1
+ 17 112
+ 12239 1
= 12240 6527
spec 5731 17 5732
spec 12241 1 12242
= 12236 13
spec 3519 5 3520
refl 19
law 12246
subst 12244 18 5783 12245 12247
subst 12237 12238 31 12243 12248
= 1 12236
+ 11852 1
= 12251 6526
spec 6551 5 6552
spec 12252 1 12253
subst 12250 19 20 12254 12247
subst 12235 19 31 12249 12255
gen 12256
gen 12257
gen 12258
mp 35 12233 12259
intro 12260
+ 17 13
+ 135 17
= 1 12263
spec 6551 1 6552
spec 5730 5 12265
refl 26
law 12267
subst 12264 26 12262 12266 12268
= 12234 113
refl 20
law 12271
subst 12270 8 13 6041 12272
subst 12235 12262 26 12269 12273
subst 12237 20 26 12274 12254
gen 12275
gen 12276
gen 12277
mp 30 12261 12278
intro 12279
+ 18 193
+ 17 10977
= 12281 12282
imp 21 12283
all 12284
+ 8 0
+ 5 2498
= 12286 12287
ind 21
+ 18 0
= 12290 1
= 18 25
= 1 8428
refl 2498
law 12294
subst 12293 2498 1 8463 12295
refl 8
law 12297
subst 12292 1 2498 12296 12298
add0 8
law 12300
subst 12291 8 12287 12299 12301
mp 12288 12289 12302
+ 11852 6
= 12304 1
s 19
s 12236
= 12307 1
s 20
s 12234
= 12310 1
+ 17 9
+ 112 11926
= 12313 113
= 1 10991
subst 12315 10977 9 11973 11007
refl 12312
law 12317
subst 12314 9 10977 12316 12318
= 1 12313
addS 17 8
law 12321
subst 12320 12312 12309 12322 12318
subst 12311 12312 12282 12319 12323
= 12307 193
refl 12306
law 12326
subst 12325 19 20 984 12327
subst 12308 12309 12282 12324 12328
addS 18 1
law 12330
subst 12305 12306 12282 12329 12331
intro 12332
gen 12333
mp 12285 12303 12334
gen 12335
gen 12336
mp 24 12280 12337
intro 12338
= 10977 8398
imp 14 12340
all 12341
= 2498 2
ind 14
+ 0 5
= 1 12345
refl 2
law 12347
subst 12346 2 1 11758 12348
subst 11736 1 2 12349 8463
mp 12343 12344 12350
= 11926 1
s 13
= 1 8401
spec 11 1 984
spec 10 5 12355
subst 12354 8398 12353 12356 8475
= 11926 193
refl 9
law 12359
subst 12358 8 13 984 12360
subst 12352 12353 8398 12357 12361
subst 10992 9 8398 12362 11973
intro 12363
gen 12364
mp 12342 12351 12365
gen 12366
mp 16 12339 12367
intro 12368
+ 6 193
s 10977
= 12370 12371
imp 10 12372
all 12373
+ 193 0
= 12375 8460
ind 10
+ 6 0
= 12378 1
subst 10930 1 2498 12296 10953
add0 193
law 12381
subst 12379 193 8460 12380 12382
mp 12376 12377 12383
+ 168 6
= 12385 1
s 7
s 8404
= 12388 1
s 9
s 11926
= 12391 193
refl 12390
law 12393
subst 12392 9 10977 12316 12394
= 12388 193
refl 12387
law 12397
subst 12396 7 9 984 12398
subst 12389 12390 12371 12395 12399
addS 6 1
law 12401
subst 12386 12387 12371 12400 12402
intro 12403
gen 12404
mp 12374 12384 12405
gen 12406
mp 12 12369 12407
intro 12408
+ 0 193
= 12410 193
imp 3 12411
all 12412
+ 0 0
= 12414 0
ind 3
add0 0
law 12417
mp 12415 12416 12418
+ 0 6
= 12420 1
s 2
s 12345
= 12423 193
refl 12422
law 12425
subst 12424 2 1 984 12426
addS 0 1
law 12428
subst 12421 12422 193 12427 12429
intro 12430
gen 12431
mp 12413 12419 12432
mp 4 12409 12433"
open FactorProdKernel.ReplayBlock
theorem goalOk : allowed FactorProdKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorProdKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorProdKernel.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorProdKernel.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorProdKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorProdKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorProdKernel.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorProdKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorProdKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorProdKernel.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done FactorProdKernel.Theory.pa target part8.rest := by decide +kernel
theorem verified : FactorProdKernel.accept FactorProdKernel.Theory.pa target certificate := 
  finish FactorProdKernel.Theory.pa target certificate goalOk
    (link FactorProdKernel.Theory.pa target (start certificate) 23 result0
    (link FactorProdKernel.Theory.pa target part0.rest 14 result1
    (link FactorProdKernel.Theory.pa target part1.rest 5 result2
    (link FactorProdKernel.Theory.pa target part2.rest 2 result3
    (link FactorProdKernel.Theory.pa target part3.rest 2 result4
    (link FactorProdKernel.Theory.pa target part4.rest 1 result5
    (link FactorProdKernel.Theory.pa target part5.rest 5 result6
    (link FactorProdKernel.Theory.pa target part6.rest 6 result7
    (link FactorProdKernel.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → False)) → False) :=
  FactorProdKernel.export_negative verified FactorProdKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6)))))))))))))) :=
  FactorProdKernel.export_correct verified FactorProdKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorProdReplay

-- FactorProdPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorProdReplay
open FactorProdKernel

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end FactorProdReplay
