-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact OrderPrimeIsoReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace OrderPrimePA.Peanis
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

end OrderPrimePA.Peanis



namespace OrderPrimePA.Peanis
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

end OrderPrimePA.Peanis



namespace OrderPrimePA.Peanis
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

end OrderPrimePA.Peanis



namespace OrderPrimePA.Peanis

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

end OrderPrimePA.Peanis



namespace OrderPrimePA.Peanis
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

end OrderPrimePA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace OrderPrimePA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``OrderPrimePA.Peanis.Term.var
  | "z" => some ``OrderPrimePA.Peanis.Term.zero
  | "s" => some ``OrderPrimePA.Peanis.Term.succ
  | "+" => some ``OrderPrimePA.Peanis.Term.add
  | "*" => some ``OrderPrimePA.Peanis.Term.mul
  | "bot" => some ``OrderPrimePA.Peanis.Form.bot
  | "=" => some ``OrderPrimePA.Peanis.Form.eq
  | "in" => some ``OrderPrimePA.Peanis.Form.mem
  | "imp" => some ``OrderPrimePA.Peanis.Form.imp
  | "all" => some ``OrderPrimePA.Peanis.Form.allN
  | "allS" => some ``OrderPrimePA.Peanis.Form.allS
  | "refl" => some ``OrderPrimePA.Peanis.Law.refl
  | "inj" => some ``OrderPrimePA.Peanis.Law.injective
  | "nz" => some ``OrderPrimePA.Peanis.Law.nonzero
  | "add0" => some ``OrderPrimePA.Peanis.Law.addZero
  | "addS" => some ``OrderPrimePA.Peanis.Law.addSucc
  | "mul0" => some ``OrderPrimePA.Peanis.Law.mulZero
  | "mulS" => some ``OrderPrimePA.Peanis.Law.mulSucc
  | "?" => some ``OrderPrimePA.Peanis.Proof.hole
  | "hyp" => some ``OrderPrimePA.Peanis.Proof.hyp
  | "law" => some ``OrderPrimePA.Peanis.Proof.law
  | "intro" => some ``OrderPrimePA.Peanis.Proof.intro
  | "mp" => some ``OrderPrimePA.Peanis.Proof.app
  | "dne" => some ``OrderPrimePA.Peanis.Proof.dne
  | "gen" => some ``OrderPrimePA.Peanis.Proof.genN
  | "genS" => some ``OrderPrimePA.Peanis.Proof.genS
  | "spec" => some ``OrderPrimePA.Peanis.Proof.specN
  | "specS" => some ``OrderPrimePA.Peanis.Proof.specS
  | "subst" => some ``OrderPrimePA.Peanis.Proof.subst
  | "ind" => some ``OrderPrimePA.Peanis.Proof.ind
  | "comp" => some ``OrderPrimePA.Peanis.Proof.comp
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

elab "order_prime_pa_table% " table:str : term => readTable constructorName table.getString

end OrderPrimePA.Peanis.Export



namespace OrderPrimePA.PeanisMeta.Direct
open OrderPrimePA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : OrderPrimePA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : OrderPrimePA.Peanis.Term → M Expr
  | .var n => do aM ``OrderPrimePA.Peanis.Term.var #[← natM n]
  | .zero => cM ``OrderPrimePA.Peanis.Term.zero
  | .succ x => do aM ``OrderPrimePA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``OrderPrimePA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``OrderPrimePA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end OrderPrimePA.PeanisMeta.Direct

open OrderPrimePA.Peanis Lean
namespace OrderPrimePA.PeanisMeta.Checked
open OrderPrimePA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (OrderPrimePA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : OrderPrimePA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : OrderPrimePA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end OrderPrimePA.PeanisMeta.Checked

namespace OrderPrimePA.PeanisMeta.Checked
open OrderPrimePA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end OrderPrimePA.PeanisMeta.Checked



namespace OrderPrimeIsoReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : OrderPrimePA.Peanis.Form :=
  order_prime_pa_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n6
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n7
* 4 54
s 55
+ 56 2
s 28
* 58 37
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 34 74
all 75
all 76
s 37
+ 78 2
s 44
* 80 4
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 37
= 18 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n5
* 108 4
+ 18 109
* 108 2
+ 1 111
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
imp 107 120
imp 121 6
imp 122 6
all 123
imp 124 6
v n9
* 4 126
s 127
+ 128 2
= 129 60
imp 130 6
all 131
imp 132 6
+ 65 127
= 44 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 133 139
imp 140 6
imp 53 141
imp 34 142
all 143
all 144
imp 145 96
imp 146 6
imp 147 6
imp 27 148
imp 149 6
imp 150 6
all 151
imp 152 6
imp 153 6
all 154
imp 155 6
* 54 4
+ 18 157
* 54 2
+ 1 159
= 158 160
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
imp 156 168
imp 169 6
imp 170 6
all 171
imp 172 6
* 18 2
= 174 4
imp 175 6
all 176
imp 177 6
imp 173 178
imp 178 173
imp 180 6
imp 179 181
imp 182 6
all 183
imp 184 6
imp 9 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 125 190
imp 9 191
all 192
all 193
all 194
= 3 18
imp 196 6
all 197
imp 198 6
v n10
* 4 200
s 201
+ 202 2
= 203 60
imp 204 6
all 205
imp 206 6
+ 65 201
= 44 208
imp 209 6
all 210
imp 211 6
imp 212 6
imp 207 213
imp 214 6
imp 53 215
imp 34 216
all 217
all 218
imp 219 96
imp 220 6
imp 221 6
imp 27 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
v n8
* 231 4
+ 18 232
* 231 2
+ 1 234
= 233 235
imp 236 6
all 237
imp 238 6
imp 239 6
all 240
imp 241 6
imp 242 6
imp 230 243
imp 244 6
imp 245 6
all 246
imp 247 6
* 37 2
= 249 4
imp 250 6
all 251
imp 252 6
imp 248 253
imp 253 248
imp 255 6
imp 254 256
imp 257 6
all 258
imp 259 6
imp 199 260
imp 261 6
imp 156 243
imp 263 6
imp 264 6
all 265
imp 266 6
imp 267 178
imp 178 267
imp 269 6
imp 268 270
imp 271 6
all 272
imp 273 6
imp 9 274
imp 275 6
* 4 2
= 277 37
imp 278 6
all 279
imp 280 6
= 277 18
imp 282 6
all 283
imp 284 6
= 2 1
imp 285 286
imp 281 287
all 288
* 18 4
= 3 290
imp 291 6
all 292
imp 293 6
* 200 126
* 4 295
s 296
+ 297 2
= 298 60
imp 299 6
all 300
imp 301 6
+ 65 296
= 44 303
imp 304 6
all 305
imp 306 6
imp 307 6
imp 302 308
imp 309 6
imp 53 310
imp 34 311
all 312
all 313
imp 314 96
imp 315 6
imp 316 6
imp 27 317
imp 318 6
imp 319 6
all 320
imp 321 6
imp 322 6
all 323
imp 324 6
imp 325 243
imp 326 6
imp 327 6
all 328
imp 329 6
* 37 18
* 331 2
= 332 4
imp 333 6
all 334
imp 335 6
imp 330 336
imp 336 330
imp 338 6
imp 337 339
imp 340 6
all 341
imp 342 6
imp 294 343
imp 344 6
imp 289 345
imp 276 346
imp 262 347
all 348
all 349
all 350
all 351
all 352
= 29 54
imp 354 6
all 355
imp 356 6
* 4 231
s 358
+ 359 2
= 360 60
imp 361 6
all 362
imp 363 6
+ 65 358
= 44 365
imp 366 6
all 367
imp 368 6
imp 369 6
imp 364 370
imp 371 6
imp 53 372
imp 357 373
all 374
all 375
+ 80 2
s 108
* 378 4
s 379
= 377 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 44
= 18 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 27 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
imp 107 168
imp 406 6
imp 407 6
all 408
imp 409 6
* 231 30
= 29 411
imp 412 6
all 413
imp 414 6
imp 415 142
all 416
all 417
* 30 44
s 419
* 420 4
s 421
= 79 422
imp 423 6
all 424
imp 425 6
* 2 422
+ 427 37
= 18 428
imp 429 6
all 430
imp 431 6
imp 432 6
imp 426 433
imp 434 6
imp 435 6
imp 418 436
imp 437 6
imp 438 6
imp 27 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 444 6
all 445
imp 446 6
imp 447 168
imp 448 6
imp 449 6
all 450
imp 451 6
imp 410 452
imp 452 410
imp 454 6
imp 453 455
imp 456 6
imp 405 457
all 458
all 459
all 460
all 461
all 462
= 11 4
imp 464 6
all 465
imp 466 6
imp 286 6
= 2 4
imp 468 469
imp 285 470
all 471
imp 472 6
imp 467 473
imp 474 6
= 79 380
imp 476 6
all 477
imp 478 6
+ 385 37
= 18 480
imp 481 6
all 482
imp 483 6
imp 484 6
imp 479 485
imp 486 6
imp 487 6
imp 376 488
imp 489 6
imp 490 6
imp 27 491
imp 492 6
imp 493 6
all 494
imp 495 6
imp 496 6
all 497
imp 498 6
+ 4 2
= 500 44
imp 501 6
all 502
imp 503 6
= 37 2
imp 230 505
all 506
imp 507 6
imp 504 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 178 513
imp 499 514
all 515
all 516
all 517
imp 475 518
all 519
= 11 108
imp 521 6
all 522
imp 523 6
= 277 30
imp 525 6
all 526
imp 527 6
= 2 108
imp 468 529
imp 528 530
all 531
imp 532 6
imp 524 533
imp 534 6
s 231
= 29 536
imp 537 6
all 538
imp 539 6
imp 540 142
all 541
all 542
+ 378 2
s 30
s 545
* 546 4
s 547
= 544 548
imp 549 6
all 550
imp 551 6
* 2 548
+ 553 108
= 18 554
imp 555 6
all 556
imp 557 6
imp 558 6
imp 552 559
imp 560 6
imp 561 6
imp 543 562
imp 563 6
imp 564 6
imp 27 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
= 29 231
imp 574 6
all 575
imp 576 6
imp 577 142
all 578
all 579
* 545 4
s 581
= 377 582
imp 583 6
all 584
imp 585 6
* 2 582
+ 587 44
= 18 588
imp 589 6
all 590
imp 591 6
imp 592 6
imp 586 593
imp 594 6
imp 595 6
imp 580 596
imp 597 6
imp 598 6
imp 27 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
= 2 18
imp 608 6
imp 609 285
imp 281 610
imp 607 611
imp 573 612
imp 535 613
all 614
all 615
all 616
all 617
all 618
imp 357 142
all 620
all 621
imp 622 394
imp 623 6
imp 624 6
imp 27 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
= 37 277
= 111 4
imp 635 6
all 636
imp 637 6
imp 638 6
imp 639 6
imp 634 640
imp 641 6
imp 642 6
imp 633 643
imp 644 6
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 9 654
all 655
imp 475 656
all 657
imp 658 6
imp 619 659
imp 660 6
imp 661 6
imp 520 662
imp 663 6
imp 664 6
imp 463 665
imp 666 6
imp 667 6
imp 353 668
imp 669 6
imp 670 6
imp 195 671
imp 672 6"
noncomputable def certificate : OrderPrimePA.Peanis.Proof :=
  order_prime_pa_table% "z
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
+ 51 1
= 249 5
imp 250 89
all 251
imp 252 89
s 51
+ 254 1
* 51 5
s 256
= 255 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 51
= 17 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
v n6
= 184 271
imp 272 89
all 273
imp 274 89
* 183 127
s 276
= 7 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 5
= 142 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
v n7
* 5 291
s 292
+ 293 1
s 183
* 295 127
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 292
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 290 310
imp 275 311
all 312
all 313
s 127
+ 315 1
s 142
* 317 5
s 318
= 316 319
imp 320 89
all 321
imp 322 89
* 1 319
+ 324 127
= 17 325
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
imp 332 89
imp 314 333
imp 334 89
imp 335 89
imp 270 336
imp 337 89
imp 338 89
all 339
imp 340 89
imp 341 89
all 342
imp 343 89
v n5
* 345 5
+ 17 346
* 345 1
+ 51 348
= 347 349
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
imp 344 357
imp 358 89
imp 359 89
all 360
imp 361 89
v n8
* 5 363
s 364
+ 365 1
= 366 297
imp 367 89
all 368
imp 369 89
+ 302 364
= 142 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 370 376
imp 377 89
imp 290 378
imp 275 379
all 380
all 381
imp 382 333
imp 383 89
imp 384 89
imp 270 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
* 271 5
+ 17 394
* 271 1
+ 51 396
= 395 397
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 404 89
imp 393 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 7 17
imp 411 89
all 412
imp 413 89
v n9
* 5 415
s 416
+ 417 1
= 418 297
imp 419 89
all 420
imp 421 89
+ 302 416
= 142 423
imp 424 89
all 425
imp 426 89
imp 427 89
imp 422 428
imp 429 89
imp 290 430
imp 275 431
all 432
all 433
imp 434 333
imp 435 89
imp 436 89
imp 270 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
* 291 5
+ 17 446
* 291 1
+ 51 448
= 447 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 89
imp 445 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
imp 414 463
imp 253 464
all 465
imp 466 89
imp 410 467
imp 468 89
imp 469 89
imp 219 470
imp 471 89
imp 472 89
imp 253 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 362 478
imp 253 479
all 480
all 481
all 482
imp 253 212
all 484
= 249 6
imp 486 89
all 487
imp 488 89
all 489
= 7 315
imp 491 89
all 492
imp 493 89
* 315 1
+ 495 5
= 496 17
imp 497 89
all 498
imp 499 89
imp 500 89
imp 494 501
imp 502 89
imp 503 89
all 504
imp 505 89
all 506
all 507
= 7 127
imp 509 89
all 510
imp 511 89
+ 69 1
= 513 127
imp 514 89
imp 512 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 253 523
all 524
all 525
= 184 0
imp 527 89
all 528
imp 529 89
* 5 345
s 531
+ 532 1
= 533 297
imp 534 89
all 535
imp 536 89
+ 302 531
= 142 538
imp 539 89
all 540
imp 541 89
imp 542 89
imp 537 543
imp 544 89
imp 290 545
imp 530 546
all 547
all 548
imp 270 89
imp 549 550
imp 551 89
imp 552 89
imp 270 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
= 249 17
imp 563 89
all 564
imp 565 89
= 249 69
imp 567 89
all 568
imp 569 89
imp 253 570
imp 566 571
all 572
all 573
* 127 1
= 575 17
imp 576 89
all 577
imp 578 89
= 575 69
imp 580 89
all 581
imp 582 89
imp 579 583
all 584
all 585
all 586
= 25 69
imp 588 89
all 589
imp 590 89
imp 253 591
all 592
all 593
= 8 127
imp 595 89
all 596
imp 597 89
= 59 17
imp 599 89
all 600
imp 601 89
imp 598 602
imp 253 603
all 604
imp 136 89
imp 605 606
imp 607 89
imp 608 89
imp 253 609
imp 610 89
imp 611 89
all 612
imp 613 89
all 614
all 615
* 277 1
+ 617 5
= 618 142
imp 619 89
all 620
imp 621 89
imp 622 89
imp 281 623
imp 624 89
imp 625 290
all 626
all 627
all 628
all 629
imp 290 89
all 631
imp 632 89
all 633
all 634
all 635
* 5 5
* 5 637
s 638
= 58 639
imp 640 89
all 641
imp 642 89
imp 253 643
all 644
* 127 17
* 646 59
* 163 70
= 647 648
all 649
all 650
all 651
all 652
= 249 142
imp 654 89
all 655
imp 656 89
= 8 142
imp 658 89
all 659
imp 660 89
= 59 345
imp 662 89
all 663
imp 664 89
imp 661 665
imp 253 666
all 667
= 25 127
imp 669 89
all 670
imp 671 89
* 183 345
s 673
* 674 5
* 315 345
s 676
* 677 1
s 678
= 675 679
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 414 686
imp 672 687
imp 668 688
imp 657 689
all 690
all 691
all 692
all 693
s 70
* 5 695
+ 696 1
* 17 697
s 698
s 69
* 700 695
= 699 701
all 702
all 703
all 704
= 59 127
imp 706 89
all 707
imp 708 89
imp 219 709
imp 253 710
all 711
* 6 142
s 713
* 714 1
* 315 142
s 716
* 717 17
s 718
= 715 719
imp 720 89
all 721
imp 722 89
imp 512 723
all 724
imp 725 89
all 726
imp 727 89
imp 712 728
imp 566 729
all 730
all 731
s 495
+ 646 5
* 733 734
+ 17 735
* 1 734
+ 737 17
* 738 315
+ 739 5
= 736 740
all 741
all 742
all 743
all 744
= 184 717
imp 746 89
all 747
imp 748 89
* 1 717
+ 750 17
= 345 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
* 717 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 345 5
= 764 751
imp 765 89
all 766
imp 767 89
imp 768 89
imp 749 769
imp 770 89
imp 763 771
imp 758 772
all 773
all 774
all 775
all 776
all 777
= 249 127
imp 779 89
all 780
imp 781 89
= 59 142
imp 783 89
all 784
imp 785 89
imp 598 786
imp 253 787
all 788
= 5 751
imp 790 89
all 791
imp 792 89
imp 793 89
imp 749 794
imp 795 89
= 184 345
imp 797 89
all 798
imp 799 89
* 183 271
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 291 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 127 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 598 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 290 661
all 840
all 841
all 842
all 843
imp 215 414
all 845
all 846
+ 317 1
s 345
= 848 849
imp 850 89
all 851
imp 852 89
+ 318 127
= 854 345
* 317 1
+ 856 17
= 857 345
imp 858 219
imp 855 859
imp 853 860
all 861
all 862
all 863
all 864
all 865
all 866
= 184 315
imp 868 89
all 869
imp 870 89
+ 495 17
= 872 142
imp 873 89
all 874
imp 875 89
imp 876 89
imp 871 877
imp 878 89
= 496 142
imp 880 89
all 881
imp 882 89
imp 883 89
imp 494 884
imp 885 89
imp 886 119
imp 879 887
all 888
all 889
all 890
all 891
imp 290 625
all 893
all 894
all 895
all 896
= 7 717
imp 898 89
all 899
imp 900 89
+ 750 5
= 345 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 901 907
imp 908 89
imp 909 119
imp 758 910
all 911
all 912
all 913
all 914
all 915
= 143 5
imp 917 89
all 918
imp 919 89
* 183 142
s 921
= 7 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 5
= 127 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 815 935
imp 800 936
all 937
all 938
imp 939 89
all 940
imp 941 89
imp 920 942
imp 605 943
imp 253 944
all 945
all 946
all 947
all 948
* 183 291
s 950
= 7 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 5
= 363 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
imp 964 290
imp 275 965
all 966
all 967
imp 968 89
imp 332 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
all 977
all 978
all 979
all 980
* 183 363
s 982
= 7 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 5
= 415 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 996 815
imp 800 997
all 998
all 999
= 184 127
imp 1001 89
all 1002
imp 1003 89
= 345 928
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 926 1009
imp 1010 89
imp 1011 815
imp 1004 1012
imp 1000 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
s 271
= 184 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 311
all 1027
all 1028
* 127 345
s 1030
+ 1031 1
s 317
* 1033 5
s 1034
= 1032 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 1030
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
imp 1048 89
imp 1029 1049
imp 1050 89
imp 1051 89
imp 270 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 344 1060
all 1061
all 1062
all 1063
imp 344 89
all 1065
imp 1066 89
all 1067
all 1068
+ 142 346
+ 127 348
= 1070 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
+ 127 346
+ 17 348
= 1079 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 1070 1080
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1087 1094
imp 1078 1095
all 1096
all 1097
all 1098
all 1099
* 142 5
+ 127 1101
* 142 1
+ 17 1103
= 1102 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
+ 17 1101
+ 127 1103
= 1112 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1111 1120
all 1121
all 1122
all 1123
+ 161 346
+ 646 348
= 1125 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1078 1133
all 1134
all 1135
all 1136
all 1137
* 5 271
s 1139
+ 1140 1
= 1141 297
imp 1142 89
all 1143
imp 1144 89
+ 302 1139
= 142 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 290 1153
imp 530 1154
all 1155
all 1156
= 316 257
imp 1158 89
all 1159
imp 1160 89
+ 262 127
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 1157 1170
imp 1171 89
imp 1172 89
imp 270 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 1 51
imp 1181 1182
all 1183
all 1184
= 316 1035
imp 1186 89
all 1187
imp 1188 89
+ 1040 127
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1197 89
imp 1029 1198
imp 1199 89
imp 1200 89
imp 270 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 184 291
imp 1210 89
all 1211
imp 1212 89
imp 1213 379
all 1214
all 1215
* 849 5
s 1217
= 316 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 127
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1216 1232
imp 1233 89
imp 1234 89
imp 270 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
* 1 127
= 5 1244
imp 1245 89
imp 1243 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1209 1251
all 1252
all 1253
all 1254
= 848 1218
imp 1256 89
all 1257
imp 1258 89
+ 1223 142
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1216 1268
imp 1269 89
imp 1270 89
imp 270 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1243 119
imp 1279 1280
all 1281
all 1282
all 1283
all 1284
+ 363 271
= 184 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 431
all 1291
all 1292
* 345 127
s 1294
+ 1295 1
+ 271 142
s 1297
* 1298 5
s 1299
= 1296 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 1294
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
imp 1313 89
imp 1293 1314
imp 1315 89
imp 1316 89
imp 270 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 445 1325
all 1326
all 1327
imp 344 1328
all 1329
all 1330
all 1331
imp 1243 405
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
+ 291 271
= 184 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 379
all 1343
all 1344
+ 345 142
s 1346
* 1347 5
s 1348
= 316 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1345 1363
imp 1364 89
imp 1365 89
imp 270 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 405
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 410
imp 1337 1380
all 1381
all 1382
all 1383
all 1384
+ 17 163
+ 17 575
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
all 1395
* 17 142
+ 1397 346
* 17 127
+ 1399 348
= 1398 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1078 1407
all 1408
all 1409
all 1410
all 1411
+ 345 394
+ 142 396
= 1413 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
+ 127 394
+ 17 396
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
+ 1294 394
+ 161 396
= 1431 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1430 1439
imp 1421 1440
all 1441
all 1442
all 1443
all 1444
all 1445
imp 410 1379
imp 1337 1447
all 1448
all 1449
all 1450
all 1451
* 291 271
= 184 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 379
all 1458
all 1459
* 345 142
s 1461
* 1462 5
s 1463
= 316 1464
imp 1465 89
all 1466
imp 1467 89
* 1 1464
+ 1469 127
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
imp 1477 89
imp 1460 1478
imp 1479 89
imp 1480 89
imp 270 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 405
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
all 1494
imp 362 1495
all 1496
all 1497
all 1498
imp 512 463
imp 253 1500
all 1501
= 70 5
imp 1503 89
all 1504
imp 1505 89
imp 410 1506
imp 1502 1507
imp 1337 1508
imp 566 1509
all 1510
all 1511
all 1512
all 1513
imp 462 1506
imp 1506 462
imp 1516 89
imp 1515 1517
imp 1518 89
all 1519
imp 1520 89
imp 253 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 362 1526
imp 253 1527
all 1528
all 1529
all 1530
= 316 345
imp 1532 89
all 1533
imp 1534 89
* 142 127
+ 1536 17
= 1537 345
imp 1538 89
imp 1535 1539
imp 1540 89
= 7 345
imp 1542 89
all 1543
imp 1544 89
+ 1101 1
= 1546 345
imp 1547 89
imp 1545 1548
imp 1549 89
= 127 5
= 17 1
imp 1552 89
imp 1551 1553
imp 1554 89
imp 1550 1555
imp 1541 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
= 17 0
= 5 0
imp 1564 1565
= 7 142
imp 1567 89
all 1568
imp 1569 89
+ 646 1
= 1571 142
imp 1572 89
imp 1570 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 782 1578
imp 1579 89
imp 1566 1580
imp 1581 89
imp 1564 206
+ 163 1
= 1584 142
imp 1585 89
imp 1570 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 782 1591
imp 1592 89
imp 1583 1593
imp 1594 89
imp 1595 119
imp 1582 1596
all 1597
all 1598
all 1599
all 1600
imp 517 1582
all 1602
all 1603
all 1604
all 1605
= 1584 17
imp 1607 89
imp 1570 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 782 1613
imp 1614 89
imp 1583 1615
imp 1616 89
imp 1617 1503
imp 579 1618
all 1619
all 1620
all 1621
imp 231 89
all 1623
imp 1624 89
imp 1625 206
all 1626
imp 602 602
imp 102 1628
all 1629
imp 1630 89
imp 92 1631
imp 1632 89
imp 1633 89
imp 102 1634
imp 1635 89
all 1636
= 1 127
imp 1564 1638
+ 575 5
= 1640 142
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 512 1645
imp 1646 89
imp 782 1647
imp 1648 89
imp 1639 1649
imp 1650 89
imp 517 1651
all 1652
all 1653
all 1654
all 1655
= 1 17
imp 1565 1657
+ 70 5
= 1659 127
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 414 1664
imp 1665 89
imp 566 1666
imp 1667 89
imp 1658 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
all 1673
all 1674
imp 709 602
imp 786 1676
all 1677
imp 1678 89
imp 602 1679
imp 1680 89
imp 1681 89
imp 709 1682
imp 1683 89
imp 786 602
imp 709 1685
all 1686
imp 1687 89
imp 709 1688
imp 1689 89
imp 1690 89
imp 602 1691
imp 1692 89
imp 1684 1693
all 1694
all 1695
all 1696
= 575 18
imp 1698 89
all 1699
imp 1700 89
= 575 5
imp 1702 89
all 1703
imp 1704 89
imp 1701 1705
imp 579 1706
all 1707
all 1708
all 1709
imp 1701 579
imp 1705 1711
all 1712
all 1713
all 1714
+ 0 575
= 1386 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 1506
all 1724
all 1725
= 1103 127
imp 1727 89
all 1728
imp 1729 89
imp 1111 1087
imp 1730 1731
all 1732
all 1733
all 1734
all 1735
imp 1506 1723
all 1737
all 1738
imp 665 602
imp 786 1740
all 1741
imp 1742 89
imp 786 1743
imp 1744 89
imp 1745 89
imp 709 1746
imp 1747 89
imp 709 1740
all 1749
imp 1750 89
imp 786 1751
imp 1752 89
imp 1753 89
imp 602 1754
imp 1755 89
imp 1748 1756
imp 1078 1757
all 1758
all 1759
all 1760
all 1761
imp 1565 206
imp 566 520
imp 1764 89
imp 1763 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
all 1770
all 1771
imp 1651 517
imp 1582 1773
imp 782 1774
all 1775
all 1776
all 1777
all 1778
imp 1651 514
imp 1582 1780
all 1781
all 1782
all 1783
all 1784
+ 142 575
= 1386 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1670 1793
all 1794
all 1795
all 1796
= 127 0
= 5 17
imp 1798 1799
= 184 142
imp 1801 89
all 1802
imp 1803 89
+ 1103 17
= 1805 127
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 657 1812
imp 1813 89
imp 1800 1814
imp 1815 89
imp 665 1685
all 1817
imp 1818 89
imp 709 1819
imp 1820 89
imp 1821 89
imp 786 1822
imp 1823 89
imp 1756 1824
imp 1816 1825
all 1826
all 1827
all 1828
all 1829
imp 1684 89
all 1831
imp 1832 89
imp 672 1833
all 1834
all 1835
all 1836
all 1833
all 1838
imp 1506 1705
imp 579 1840
all 1841
all 1842
all 1843
* 646 1
= 1845 163
imp 1846 89
all 1847
imp 1848 89
imp 1506 1849
all 1850
all 1851
all 1852
imp 1564 89
imp 1849 1506
imp 1854 1855
all 1856
all 1857
all 1858
= 575 345
imp 1860 89
all 1861
imp 1862 89
= 575 142
imp 1864 89
all 1865
imp 1866 89
= 59 271
imp 1868 89
all 1869
imp 1870 89
imp 665 786
imp 1871 1872
all 1873
imp 1874 89
imp 1867 1875
imp 1876 89
imp 1877 89
imp 1863 1878
imp 1879 89
* 17 345
= 59 1881
imp 1882 89
all 1883
imp 1884 89
= 59 1397
imp 1886 89
all 1887
imp 1888 89
= 59 1399
imp 1890 89
all 1891
imp 1892 89
imp 1889 1893
imp 1885 1894
imp 1880 1895
all 1896
all 1897
all 1898
all 1899
all 1900
= 0 0
imp 1902 206
= 249 0
imp 1904 89
all 1905
imp 1906 89
= 7 0
imp 1908 89
all 1909
imp 1910 89
* 0 5
+ 1912 1
= 1913 17
imp 1914 89
imp 1911 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1907 1920
imp 1921 89
imp 1903 1922
imp 1923 89
imp 1924 206
all 1925
all 1926
= 70 142
imp 1928 89
all 1929
imp 1930 89
= 70 127
imp 1932 89
all 1933
imp 1934 89
imp 786 709
imp 665 1936
all 1937
imp 1938 89
imp 1935 1939
imp 1940 89
imp 1941 89
imp 1931 1942
imp 1943 89
= 513 1536
imp 1945 89
imp 512 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 566 1951
imp 1952 89
imp 1763 1953
imp 1954 89
= 1103 5
imp 1956 89
all 1957
imp 1958 89
= 348 5
imp 1960 89
all 1961
imp 1962 89
imp 1959 1506
imp 1963 1964
all 1965
imp 1966 89
imp 1705 1967
imp 1968 89
imp 1969 89
imp 1959 1970
imp 1971 89
imp 1955 1972
imp 1944 1973
all 1974
all 1975
all 1976
all 1977
imp 119 1506
all 1979
all 1980
imp 602 1182
imp 709 1982
all 1983
= 55 17
imp 1985 89
all 1986
imp 1987 89
= 59 51
imp 1989 89
all 1990
imp 1991 89
imp 602 1992
imp 709 1993
all 1994
imp 1995 89
imp 97 1996
imp 1997 89
imp 1998 89
imp 1988 1999
imp 2000 89
imp 1984 2001
all 2002
all 2003
= 70 69
imp 2005 89
all 2006
imp 2007 89
= 59 69
imp 2009 89
all 2010
imp 2011 89
= 1845 5
imp 2013 89
all 2014
imp 2015 89
imp 1506 2016
imp 1705 2017
all 2018
imp 2019 89
imp 2012 2020
imp 2021 89
imp 2022 89
imp 2008 2023
imp 2024 89
imp 1984 2025
all 2026
all 2027
imp 709 1182
imp 602 2029
all 2030
= 59 646
imp 2032 89
all 2033
imp 2034 89
imp 2035 709
imp 709 2035
imp 2037 89
imp 2036 2038
imp 2039 89
imp 2031 2040
all 2041
all 2042
all 2043
imp 1213 431
all 2045
all 2046
imp 2047 1268
imp 2048 89
imp 2049 89
imp 270 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
* 415 363
* 5 2059
s 2060
+ 2061 1
= 2062 297
imp 2063 89
all 2064
imp 2065 89
+ 302 2060
= 142 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 290 2074
imp 1213 2075
all 2076
all 2077
s 1536
+ 2079 1
= 2080 1218
imp 2081 89
all 2082
imp 2083 89
+ 1223 1536
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 2078 2093
imp 2094 89
imp 2095 89
imp 270 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1243 2104
imp 2058 2105
all 2106
all 2107
all 2108
all 2109
all 2110
* 363 291
* 5 2112
s 2113
+ 2114 1
= 2115 297
imp 2116 89
all 2117
imp 2118 89
+ 302 2113
= 142 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 290 2127
imp 275 2128
all 2129
all 2130
imp 2131 333
imp 2132 89
imp 2133 89
imp 270 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 405
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 344 405
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 410
imp 2147 2153
all 2154
all 2155
all 2156
all 2157
imp 1984 2031
all 2159
all 2160
imp 2152 2147
imp 410 2162
all 2163
all 2164
all 2165
all 2166
v n10
* 5 2168
s 2169
+ 2170 1
= 2171 297
imp 2172 89
all 2173
imp 2174 89
+ 302 2169
= 142 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 290 2183
imp 275 2184
all 2185
all 2186
imp 2187 333
imp 2188 89
imp 2189 89
imp 270 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
* 363 5
+ 17 2199
* 363 1
+ 51 2201
= 2200 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2198 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 1705
imp 1705 2215
imp 2217 89
imp 2216 2218
imp 2219 89
all 2220
imp 2221 89
imp 566 2222
imp 2223 89
imp 445 2210
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 1506
imp 1506 2229
imp 2231 89
imp 2230 2232
imp 2233 89
all 2234
imp 2235 89
imp 253 2236
imp 2237 89
* 2168 415
* 5 2239
s 2240
+ 2241 1
= 2242 297
imp 2243 89
all 2244
imp 2245 89
+ 302 2240
= 142 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 290 2254
imp 275 2255
all 2256
all 2257
imp 2258 333
imp 2259 89
imp 2260 89
imp 270 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 2210
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 2016
imp 2016 2274
imp 2276 89
imp 2275 2277
imp 2278 89
all 2279
imp 2280 89
imp 570 2281
imp 2282 89
imp 1984 2283
imp 2238 2284
imp 2224 2285
all 2286
all 2287
all 2288
all 2289
all 2290
* 363 271
= 184 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 431
all 2297
all 2298
* 271 142
s 2300
* 2301 5
s 2302
= 316 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 127
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2316 89
imp 2299 2317
imp 2318 89
imp 2319 89
imp 270 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 344 2328
all 2329
all 2330
imp 344 2331
all 2332
all 2333
all 2334
imp 344 457
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2328 457
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2340 2345
imp 2345 2340
imp 2347 89
imp 2346 2348
imp 2349 89
imp 1279 2350
all 2351
all 2352
all 2353
all 2354
all 2355
imp 207 123
imp 1506 2357
all 2358
all 2359
= 48 5
imp 2361 89
all 2362
imp 2363 89
imp 2364 206
all 2365
imp 602 119
imp 1506 2367
all 2368
all 2369
imp 1992 1182
all 2371
= 255 5
imp 2373 89
all 2374
imp 2375 89
imp 1182 89
= 1 5
imp 2377 2378
imp 602 2379
all 2380
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 89
imp 2378 89
imp 2386 89
imp 2377 2387
imp 2388 89
imp 2389 89
imp 602 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2385 2395
imp 2376 2396
all 2397
imp 1565 89
imp 207 2399
imp 1506 2400
all 2401
all 2402
imp 414 89
imp 2376 2404
imp 2405 89
imp 2406 89
imp 602 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2385 2412
imp 2376 2413
all 2414
* 0 0
+ 2416 1
= 2417 0
imp 2418 89
all 2419
imp 2420 89
* 51 51
= 249 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 201 89
imp 2430 219
all 2431
all 2432
s 637
+ 2434 1
* 6 6
= 2435 2436
imp 2437 89
all 2438
imp 2439 89
all 2440
+ 637 1
= 2442 637
imp 2443 89
all 2444
imp 2445 89
imp 2440 89
imp 2446 2447
imp 2448 89
all 2449
= 2442 17
imp 2451 89
all 2452
imp 2453 89
= 184 2436
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2454 2459
imp 2460 89
= 2442 315
imp 2462 89
all 2463
imp 2464 89
s 315
+ 2466 1
= 2467 2436
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2461 2477
all 2478
all 2479
imp 2461 89
all 2481
imp 2482 89
all 2483
= 5 51
imp 2485 89
imp 202 2385
imp 2486 2487
imp 1506 2488
all 2489
all 2490
= 255 17
imp 2492 89
all 2493
imp 2494 89
imp 201 2385
imp 2495 2496
imp 1506 2497
all 2498
all 2499
= 848 127
imp 2501 89
all 2502
imp 2503 89
s 161
+ 2505 1
= 2506 163
imp 2507 89
all 2508
imp 2509 89
imp 123 2510
imp 566 2511
imp 2504 2512
all 2513
all 2514
all 2515
all 2516
= 7 637
imp 2518 89
all 2519
imp 2520 89
imp 2376 2521
all 2522
imp 2461 414
imp 2495 2524
all 2525
all 2526
all 2524
imp 2376 2528
all 2529
* 17 17
+ 2531 1
= 2532 127
imp 2533 89
all 2534
imp 2535 89
= 2442 127
imp 2537 89
all 2538
imp 2539 89
= 316 2436
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2540 2545
imp 2546 89
imp 2547 123
imp 2536 2548
all 2549
all 2550
all 2551
all 2548
imp 602 89
imp 2553 2554
imp 2376 2555
all 2556
imp 2557 89
imp 2376 2558
imp 2559 89
imp 2384 2560
imp 2560 2384
imp 2562 89
imp 2561 2563
imp 2564 89
all 2565
imp 709 89
imp 219 2567
imp 2376 2568
all 2569
imp 2377 1657
imp 709 2571
all 2572
imp 2573 89
imp 2495 2574
imp 2575 89
imp 2570 2576
imp 2458 2577
imp 2495 2578
all 2579
all 2580
= 255 254
imp 2582 89
all 2583
imp 2584 89
= 59 254
imp 2586 89
all 2587
imp 2588 89
= 1 254
imp 2377 2590
imp 2589 2591
all 2592
imp 2593 89
imp 2585 2594
imp 2595 89
imp 2384 2554
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2377 2601
all 2602
imp 1506 119
imp 1979 89
imp 2604 2605
imp 2606 89
imp 2384 2607
imp 2576 2608
all 2609
all 2610
imp 1992 89
imp 2384 2612
all 2613
imp 786 1182
imp 602 2615
all 2616
imp 2035 602
imp 602 2035
imp 2619 89
imp 2618 2620
imp 2621 89
imp 2617 2622
all 2623
all 2624
all 2625
imp 1959 1730
imp 344 2627
all 2628
all 2629
imp 2576 2630
all 2631
all 2632
= 127 1
imp 2198 2634
all 2635
imp 2636 89
imp 661 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 1506 2642
imp 1243 2643
all 2644
all 2645
all 2646
imp 2384 2647
all 2648
= 184 363
imp 2650 89
all 2651
imp 2652 89
imp 2653 431
all 2654
all 2655
* 1022 5
s 2657
= 848 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 142
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
imp 2671 89
imp 2656 2672
imp 2673 89
imp 2674 89
imp 270 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2047 1232
imp 2684 89
imp 2685 89
imp 270 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 1506
imp 2683 2695
imp 147 2696
all 2697
all 2698
all 2699
all 2700
all 2701
= 255 345
imp 2703 89
all 2704
imp 2705 89
= 1 345
imp 2377 2707
imp 1871 2708
all 2709
imp 2710 89
imp 2706 2711
imp 2712 89
s 363
= 184 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 431
all 2719
all 2720
+ 849 1
s 1022
* 2723 5
s 2724
= 2722 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 345
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2721 2739
imp 2740 89
imp 2741 89
imp 270 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 1657 89
imp 2751 602
imp 709 2752
imp 2683 2753
imp 2750 2754
imp 2713 2755
all 2756
all 2757
all 2758
all 2759
all 2760
= 127 59
imp 1963 89
imp 2763 89
imp 2762 2764
imp 2765 89
imp 2766 89
imp 2058 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 253 2778
all 2779
imp 2384 2780
all 2781
imp 2782 89
imp 2761 2783
imp 2784 89
imp 2785 89
imp 2649 2786
imp 2787 89
imp 2788 89
imp 2356 2789
imp 2790 89
imp 2791 89
imp 2291 2792
imp 2793 89
hyp
mp 1531 2795 2795
mp 2291 2795 2795
mp 2356 2795 2795
mp 2649 2795 2795
mp 2761 2795 2795
mp 2782 2800 2795
intro 2801
mp 2785 2799 2802
intro 2803
mp 2788 2798 2804
intro 2805
mp 2791 2797 2806
intro 2807
mp 2794 2796 2808
intro 2809
intro 2810
imp 1213 2184
all 2812
all 2813
imp 2814 1268
imp 2815 89
imp 2816 89
imp 270 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
= 396 5
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2830 89
imp 2762 2831
imp 2832 89
imp 2833 89
imp 2825 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 253 2845
imp 414 2846
all 2847
all 2848
= 7 6
imp 2850 89
all 2851
imp 2852 89
= 7 183
imp 2854 89
all 2855
imp 2856 89
imp 2857 2846
v n11
* 5 2859
s 2860
+ 2861 1
= 2862 297
imp 2863 89
all 2864
imp 2865 89
+ 302 2860
= 142 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 290 2874
imp 1213 2875
all 2876
all 2877
imp 2878 1268
imp 2879 89
imp 2880 89
imp 270 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 448 5
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2894 89
imp 2762 2895
imp 2896 89
imp 2897 89
imp 2889 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 253 2909
imp 414 2910
all 2911
spec 2912 208 2795
spec 2858 1 2913
spec 107 208 2795
mp 2853 2914 2915
gen 2916
intro 2917
all 2858
imp 2848 2919
all 2920
imp 1911 2779
all 2922
ind 2848
spec 196 1 2795
imp 112 201
imp 530 2926
= 316 17
imp 2928 89
all 2929
imp 2930 89
= 316 5
imp 2932 89
all 2933
imp 2934 89
imp 123 2935
imp 2931 2936
all 2937
spec 140 208 2795
spec 2938 0 2939
spec 2927 1 2940
mp 1911 2941 2795
spec 112 1 2795
mp 112 2942 2943
mp 195 2925 2944
intro 2945
dne 2946
intro 2947
gen 2948
mp 2923 2924 2949
imp 1705 89
imp 530 431
all 2952
all 2953
= 848 257
imp 2955 89
all 2956
imp 2957 89
+ 262 142
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 2954 2967
imp 2968 89
imp 2969 89
imp 270 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
= 17 59
imp 2979 2764
imp 2980 89
imp 2981 89
imp 2978 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
spec 2843 0 2795
imp 530 379
all 2992
all 2993
imp 2994 550
imp 2995 89
imp 2996 89
imp 270 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 5 55
imp 1959 89
imp 3007 89
imp 3006 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
spec 2988 51 2795
imp 530 311
all 3018
all 3019
imp 3020 550
imp 3021 89
imp 3022 89
imp 270 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
= 1 55
imp 2951 89
imp 3032 3033
imp 3034 89
imp 3035 89
imp 3031 3036
imp 3037 89
spec 3014 1 2795
spec 561 17 2795
mp 3031 2795 3040
= 1 256
spec 56 1 2795
refl 55
law 3044
subst 3042 55 1 3043 3045
mp 3032 2795 3046
mp 2951 3047 2795
intro 3048
mp 3035 3041 3049
intro 3050
mp 3038 3039 3051
intro 3052
mp 3016 3017 3053
intro 3054
mp 2990 2991 3055
intro 3056
mp 2845 2795 3057
intro 3058
= 142 59
imp 3060 2895
imp 3061 89
imp 3062 89
imp 2889 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
v n12
* 5 3075
s 3076
+ 3077 1
= 3078 297
imp 3079 89
all 3080
imp 3081 89
+ 302 3076
= 142 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 290 3090
imp 1213 3091
all 3092
all 3093
imp 3094 1268
imp 3095 89
imp 3096 89
imp 270 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
= 2201 5
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3110 89
imp 2762 3111
imp 3112 89
imp 3113 89
imp 3105 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 253 3125
imp 512 3126
spec 3127 1 2795
mp 414 3128 2795
mp 253 3129 2795
= 345 59
imp 3131 3111
imp 3132 89
imp 3133 89
imp 3105 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
v n13
* 5 3146
s 3147
+ 3148 1
= 3149 297
imp 3150 89
all 3151
imp 3152 89
+ 302 3147
= 142 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 290 3161
imp 1213 3162
all 3163
all 3164
imp 3165 1268
imp 3166 89
imp 3167 89
imp 270 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 271 59
* 415 1
= 3178 5
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3183 89
imp 3177 3184
imp 3185 89
imp 3186 89
imp 3176 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
v n14
* 5 3199
s 3200
+ 3201 1
= 3202 297
imp 3203 89
all 3204
imp 3205 89
+ 302 3200
= 142 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 290 3214
imp 1213 3215
all 3216
all 3217
imp 3218 1268
imp 3219 89
imp 3220 89
imp 270 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 291 59
* 2168 1
= 3231 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3229 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
s 415
= 184 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 3162
all 3257
all 3258
s 291
s 3260
* 3261 5
s 3262
= 848 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 142
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3276 89
imp 3259 3277
imp 3278 89
imp 3279 89
imp 270 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 3187
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
spec 3249 183 2795
imp 2718 3091
all 3298
all 3299
* 345 2168
s 3301
+ 3302 1
= 3303 2725
imp 3304 89
all 3305
imp 3306 89
+ 2730 3301
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 3300 3316
imp 3317 89
imp 3318 89
imp 270 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
* 17 291
* 3328 1
= 345 3329
imp 3330 3111
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
spec 3294 1139 2795
= 184 3260
imp 3340 89
all 3341
imp 3342 89
imp 3343 2875
all 3344
all 3345
* 142 415
s 3347
+ 3348 1
s 849
* 3350 5
s 3351
= 3349 3352
imp 3353 89
all 3354
imp 3355 89
* 1 3352
+ 3357 3347
= 17 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3356 3363
imp 3364 89
imp 3365 89
imp 3346 3366
imp 3367 89
imp 3368 89
imp 270 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
* 1139 1
= 142 3378
imp 3379 2895
imp 3380 89
imp 3381 89
imp 3377 3382
imp 3383 89
spec 3336 1 2795
imp 2653 3091
all 3386
all 3387
= 316 2658
imp 3389 89
all 3390
imp 3391 89
+ 2663 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 89
imp 3388 3401
imp 3402 89
imp 3403 89
imp 270 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
* 127 2168
s 3413
+ 3414 1
= 3415 2725
imp 3416 89
all 3417
imp 3418 89
+ 2730 3413
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 3300 3428
imp 3429 89
imp 3430 89
imp 270 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3412 3439
imp 275 3162
all 3441
all 3442
imp 3443 333
imp 3444 89
imp 3445 89
imp 270 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 1026 3162
all 3455
all 3456
* 127 2859
s 3458
+ 3459 1
= 3460 1035
imp 3461 89
all 3462
imp 3463 89
+ 1040 3458
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 3472 89
imp 3457 3473
imp 3474 89
imp 3475 89
imp 270 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3454 3484
all 3485
spec 1063 271 2795
spec 3486 17 3487
spec 3440 5 3488
mp 2889 3489 2795
mp 3377 2795 3490
= 345 1
* 271 127
* 291 142
= 3494 1
* 271 59
* 291 69
= 3497 1
* 1 1139
* 3328 5
= 1 3500
= 3500 1
* 1 271
* 5 3503
* 17 292
= 3505 1
* 64 271
* 5 17
* 3508 1
* 5 70
= 3509 3510
spec 86 1 2795
spec 85 5 3512
spec 3511 271 3513
* 59 271
* 69 291
* 1 291
= 3516 3517
* 1 17
= 70 3519
spec 66 5 2795
spec 3520 1 3521
refl 3515
law 3523
subst 3518 59 64 3522 3524
= 1 3516
* 163 1
* 127 59
= 3527 3528
all 3529
spec 86 5 2795
spec 3530 1 3531
spec 84 271 3532
subst 3526 3515 3504 3533 3524
subst 3506 3515 3507 3525 3534
subst 3506 3507 3499 3514 3535
* 5 396
* 17 446
= 3538 70
= 448 3517
spec 66 271 2795
spec 3540 1 3541
refl 3537
law 3543
subst 3539 396 3503 3542 3544
* 17 448
= 3329 3546
spec 3530 271 3531
spec 3547 1 3548
subst 3502 3537 3504 3545 3549
subst 3502 3504 3499 3536 3550
refl 3378
law 3552
subst 3501 3378 3499 3551 3553
* 271 64
* 291 3508
= 3556 1
* 1 394
* 291 17
* 5 3559
= 3560 59
spec 3540 5 3541
refl 3558
law 3563
subst 3561 394 1139 3562 3564
* 3503 5
* 292 1
* 5 448
= 3567 3568
spec 85 271 3512
spec 3569 5 3570
* 396 5
* 446 17
= 3573 3519
refl 3572
law 3575
subst 3574 396 3503 3542 3576
= 1 3573
* 446 1
* 291 59
= 3579 3580
* 2199 1
* 363 59
= 3582 3583
all 3584
spec 86 271 2795
spec 3585 1 3586
spec 3581 5 3587
subst 3578 3572 3555 3588 3576
subst 3557 3572 3566 3577 3589
subst 3557 3566 3558 3571 3590
subst 3557 3558 3499 3565 3591
= 3497 448
refl 3496
law 3594
subst 3593 59 64 3522 3595
subst 3498 3555 3499 3592 3596
subst 3498 3499 3378 3554 3597
= 3494 448
refl 3493
law 3600
subst 3599 127 59 2795 3601
subst 3495 3496 3378 3598 3602
= 1 3494
subst 3604 3493 142 2795 3601
subst 3492 3493 3378 3603 3605
mp 3379 2795 3606
mp 2894 3607 2795
intro 3608
mp 3381 3491 3609
intro 3610
mp 3384 3385 3611
intro 3612
mp 3338 3339 3613
intro 3614
mp 3296 3297 3615
intro 3616
intro 3617
mp 2894 2795 2795
intro 3619
intro 3620
mp 2896 2795 3621
intro 3622
dne 3623
mp 2894 3618 3624
intro 3625
mp 2762 2795 2795
intro 3627
intro 3628
mp 2896 2795 3629
intro 3630
dne 3631
mp 2762 3626 3632
intro 3633
mp 2897 2795 2795
intro 3635
intro 3636
mp 2899 2795 3637
intro 3638
dne 3639
mp 2897 3634 3640
intro 3641
mp 2889 2795 2795
intro 3643
intro 3644
mp 2899 2795 3645
intro 3646
dne 3647
mp 2889 3642 3648
intro 3649
mp 2900 3650 2795
mp 3251 2795 3651
intro 3652
gen 3653
mp 2902 2795 3654
intro 3655
dne 3656
mp 3198 2795 3657
intro 3658
gen 3659
mp 2905 2795 3660
intro 3661
dne 3662
mp 3145 2795 3663
intro 3664
gen 3665
mp 2908 3130 3666
intro 3667
dne 3668
intro 3669
* 345 17
= 7 3671
imp 3672 89
all 3673
imp 3674 89
= 255 142
imp 3676 89
all 3677
imp 3678 89
* 51 17
s 3680
+ 3681 1
= 3682 346
imp 3683 89
all 3684
imp 3685 89
imp 123 3686
imp 566 3687
imp 2706 3688
= 255 271
imp 3690 89
all 3691
imp 3692 89
= 3682 394
imp 3694 89
all 3695
imp 3696 89
imp 123 3697
imp 566 3698
imp 3693 3699
all 3700
= 255 127
imp 3702 89
all 3703
imp 3704 89
= 3682 163
imp 3706 89
all 3707
imp 3708 89
imp 123 3709
imp 566 3710
imp 3705 3711
all 3712
all 3713
spec 2516 51 2795
spec 3714 127 3715
spec 3701 1 3716
spec 3689 1 3717
= 1 142
imp 2377 3719
imp 665 3720
all 3721
imp 3722 89
imp 3679 3723
mp 3679 2795 2795
intro 3725
intro 3726
mp 3724 2795 3727
intro 3728
dne 3729
mp 3679 3718 3730
mp 253 3731 2795
spec 107 1 2795
mp 107 3732 3733
subst 3675 55 1 3043 3734
subst 201 575 5 2795 3735
mp 414 3670 3736
intro 3737
= 0 1
imp 3739 89
imp 3740 253
imp 112 3741
spec 225 0 2795
spec 3742 1 3743
mp 112 3744 2943
= 0 5
imp 253 3740
spec 204 0 2795
spec 3747 5 3748
mp 566 3749 2795
refl 5
law 3751
subst 1657 5 0 2795 3752
mp 3746 3750 3753
intro 3754
= 1103 0
refl 1
law 3757
subst 2378 1 0 2795 3758
mul0 127
law 3760
subst 3756 0 1 3759 3761
= 1 1101
refl 575
law 3764
subst 3763 575 5 2795 3765
subst 1552 575 0 3762 3766
mp 1565 3755 3767
intro 3768
refl 0
law 3770
subst 206 0 1 2795 3771
mp 206 3769 3772
intro 3773
mp 3740 3745 3774
mp 253 3738 3775
mp 3074 2795 3776
intro 3777
gen 3778
mp 1704 2795 3779
intro 3780
dne 3781
mp 2845 2795 3782
intro 3783
mp 2951 3059 3784
intro 3785
dne 3786
intro 3787
intro 3788
imp 1570 3126
spec 3790 1 2795
imp 136 201
imp 1004 3792
spec 2938 5 2939
spec 3793 17 3794
mp 414 3795 2795
= 316 6
imp 3797 89
all 3798
imp 3799 89
imp 3800 136
spec 247 5 2795
spec 3801 17 3802
mp 871 3803 2795
mp 672 3796 3804
mp 512 3791 3805
intro 3806
gen 3807
mp 2912 3789 3808
intro 3809
gen 3810
intro 3811
gen 3812
mp 2921 2950 3813
mp 2849 2918 3814
intro 3815
gen 3816
mp 2782 2811 3817
intro 3818
= 8 849
imp 3820 89
all 3821
imp 3822 89
imp 275 2875
all 3824
all 3825
imp 3826 333
imp 3827 89
imp 3828 89
imp 270 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 1552
all 3838
imp 3839 89
imp 3823 3840
imp 3841 89
imp 3842 89
all 3843
imp 3256 2184
all 3845
all 3846
= 316 3263
imp 3848 89
all 3849
imp 3850 89
+ 3268 127
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 89
imp 3847 3860
imp 3861 89
imp 3862 89
imp 270 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 8 1022
imp 3872 89
all 3873
imp 3874 89
imp 275 3091
all 3876
all 3877
imp 3878 333
imp 3879 89
imp 3880 89
imp 270 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 2634
all 3890
imp 3891 89
imp 3875 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 1506 3897
imp 3871 3898
s 2168
= 184 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 2875
all 3905
all 3906
s 2714
* 3908 5
s 3909
= 316 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 127
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
imp 3923 89
imp 3907 3924
imp 3925 89
imp 3926 89
imp 270 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
= 8 3260
imp 3936 89
all 3937
imp 3938 89
imp 3454 2634
all 3940
imp 3941 89
imp 3939 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 1506 3947
imp 3935 3948
all 3949
imp 3094 1232
imp 3951 89
imp 3952 89
imp 270 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 275 3215
all 3962
all 3963
imp 3964 333
imp 3965 89
imp 3966 89
imp 270 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 2634
all 3976
imp 3977 89
imp 661 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 1506 3983
imp 3961 3984
all 3985
all 3986
spec 2648 142 2795
mp 2713 3988 2795
spec 3987 315 3989
spec 3950 1 3990
spec 3899 17 3991
mp 2750 3992 2795
mp 709 3993 2795
= 1 317
imp 3995 89
imp 3837 89
all 3997
imp 3889 89
all 3999
imp 4000 89
spec 1068 345 2795
spec 4001 1 4002
imp 3961 2634
spec 4004 1 2795
mp 3837 4005 2795
refl 17
law 4007
subst 1638 17 1 4006 4008
= 184 2168
imp 4010 89
all 4011
imp 4012 89
imp 4013 2875
all 4014
all 4015
+ 1022 1
* 2714 5
s 4018
= 4017 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 271
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4032 89
imp 4016 4033
imp 4034 89
imp 4035 89
imp 270 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
= 25 271
imp 4045 89
all 4046
imp 4047 89
= 128 291
imp 4049 89
all 4050
imp 4051 89
= 184 2859
imp 4053 89
all 4054
imp 4055 89
imp 4056 3091
all 4057
all 4058
* 3252 5
s 4060
= 316 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 127
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4059 4075
imp 4076 89
imp 4077 89
imp 270 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 1506
imp 3105 4087
imp 4052 4088
= 143 363
imp 4090 89
all 4091
imp 4092 89
imp 2653 3162
all 4094
all 4095
imp 4096 2672
imp 4097 89
imp 4098 89
imp 270 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
= 184 3075
imp 4108 89
all 4109
imp 4110 89
imp 4111 3162
all 4112
all 4113
* 3900 5
s 4115
= 316 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 127
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4114 4130
imp 4131 89
imp 4132 89
imp 270 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 1506
imp 4107 4142
imp 4093 4143
all 4144
+ 345 1
= 4146 127
imp 4147 89
all 4148
imp 4149 89
= 184 415
imp 4151 89
all 4152
imp 4153 89
imp 4154 3215
all 4155
all 4156
* 3260 5
s 4158
= 848 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 142
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
imp 4172 89
imp 4157 4173
imp 4174 89
imp 4175 89
imp 270 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 3218 1232
imp 4185 89
imp 4186 89
imp 270 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 1506
imp 4184 4196
imp 4150 4197
all 4198
all 4199
v n15
* 5 4201
s 4202
+ 4203 1
= 4204 297
imp 4205 89
all 4206
imp 4207 89
+ 302 4202
= 142 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 290 4216
imp 2653 4217
all 4218
all 4219
imp 4220 2672
imp 4221 89
imp 4222 89
imp 270 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 1213 4217
all 4232
all 4233
imp 4234 1232
imp 4235 89
imp 4236 89
imp 270 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 1506
imp 4231 4246
imp 147 4247
all 4248
all 4249
all 4250
spec 2701 271 2795
spec 4251 5 4252
spec 4200 345 4253
spec 4145 1 4254
spec 4089 127 4255
spec 3801 345 3802
= 5 849
imp 4258 89
= 25 1022
imp 4260 89
all 4261
imp 4262 89
imp 1553 2935
imp 136 4264
spec 225 5 2795
spec 4265 849 4266
mp 4263 4267 2795
mp 4259 4268 2795
mp 1026 4257 4269
mp 4048 4256 4270
mp 3837 4271 2795
mp 4044 4272 2795
subst 665 1 17 4009 4273
mp 1867 2795 4274
intro 4275
gen 4276
mp 3998 4003 4277
intro 4278
dne 4279
mp 1935 2795 4280
intro 4281
= 5 127
imp 800 2184
all 4284
all 4285
* 315 5
s 4287
= 4017 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 271
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4286 4302
imp 4303 89
imp 4304 89
imp 270 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
spec 3838 127 2795
imp 800 2875
all 4315
all 4316
+ 3260 1
= 4318 4288
imp 4319 89
all 4320
imp 4321 89
+ 4293 291
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
imp 4317 4331
imp 4332 89
imp 4333 89
imp 270 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
subst 2378 1 317 2795 3758
subst 4342 317 1 4343 2795
mp 4313 4314 4344
mp 4283 2795 4345
intro 4346
dne 4347
mp 1935 2795 4348
intro 4349
mp 3996 4282 4350
intro 4351
dne 4352
intro 4353
mp 3839 2795 2795
intro 4355
intro 4356
mp 3841 2795 4357
intro 4358
dne 4359
mp 3839 4354 4360
intro 4361
mp 3823 2795 2795
intro 4363
intro 4364
mp 3841 2795 4365
intro 4366
dne 4367
mp 3823 4362 4368
intro 4369
mp 3842 4370 2795
mp 1935 2795 4371
intro 4372
gen 4373
mp 3844 3994 4374
intro 4375
dne 4376
intro 4377
intro 4378
intro 4379
intro 4380
intro 4381
gen 4382
gen 4383
gen 4384
gen 4385
gen 4386
mp 2761 3819 4387
intro 4388
imp 4154 2875
all 4390
all 4391
= 2722 4159
imp 4393 89
all 4394
imp 4395 89
+ 4164 345
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 4392 4405
imp 4406 89
imp 4407 89
imp 270 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
s 3493
+ 4417 1
= 4418 4159
imp 4419 89
all 4420
imp 4421 89
+ 4164 3493
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 4430 89
imp 4392 4431
imp 4432 89
imp 4433 89
imp 270 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4013 3091
all 4443
all 4444
s 3494
+ 4446 1
= 4447 4019
imp 4448 89
all 4449
imp 4450 89
+ 4024 3494
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4445 4460
imp 4461 89
imp 4462 89
imp 270 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 316 4019
imp 4472 89
all 4473
imp 4474 89
+ 4024 127
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 4445 4484
imp 4485 89
imp 4486 89
imp 270 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
= 1101 1
imp 4495 4496
imp 4471 4497
imp 4056 3162
all 4499
all 4500
= 848 4061
imp 4502 89
all 4503
imp 4504 89
+ 4066 142
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4501 4514
imp 4515 89
imp 4516 89
imp 270 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4501 4075
imp 4526 89
imp 4527 89
imp 270 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 119
imp 4525 4537
all 4538
imp 4195 119
imp 3229 4540
all 4541
all 4542
spec 1284 271 2795
spec 4543 142 4544
spec 4539 575 4545
spec 4498 17 4546
imp 800 3091
all 4548
all 4549
= 4447 4288
imp 4551 89
all 4552
imp 4553 89
+ 4293 3494
= 17 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
imp 4562 89
imp 4550 4563
imp 4564 89
imp 4565 89
imp 270 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
+ 2859 291
= 184 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 3091
all 4580
all 4581
* 291 127
s 4583
+ 4584 1
+ 415 345
s 4586
* 4587 5
s 4588
= 4585 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 4583
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4582 4603
imp 4604 89
imp 4605 89
imp 270 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 3961 4614
+ 3075 271
= 184 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 3162
all 4621
all 4622
* 363 127
s 4624
+ 4625 1
+ 2168 142
s 4627
* 4628 5
s 4629
= 4626 4630
imp 4631 89
all 4632
imp 4633 89
* 1 4630
+ 4635 4624
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4634 4641
imp 4642 89
imp 4643 89
imp 4623 4644
imp 4645 89
imp 4646 89
imp 270 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 3454 4655
all 4656
+ 3146 271
= 184 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 3215
all 4663
all 4664
+ 2859 142
s 4666
* 4667 5
s 4668
= 1296 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 1294
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 89
imp 4665 4683
imp 4684 89
imp 4685 89
imp 270 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 3975 4694
all 4695
all 4696
imp 4086 4697
imp 275 4217
all 4699
all 4700
imp 4701 333
imp 4702 89
imp 4703 89
imp 270 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 1290 4217
all 4713
all 4714
imp 4715 1314
imp 4716 89
imp 4717 89
imp 270 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4712 4726
all 4727
all 4728
imp 3454 4729
all 4730
spec 1331 271 2795
spec 4731 345 4732
spec 4698 127 4733
mp 4044 4734 2795
spec 4657 5 4735
spec 4615 1 4736
mp 3837 4737 2795
subst 4574 764 142 2795 4738
mp 4442 4547 4739
mp 4416 4740 2795
= 575 575
= 1103 1101
imp 4743 89
spec 4744 1 2795
mp 4742 4745 3765
intro 4746
subst 1963 575 17 4741 4747
mp 1730 2795 4748
intro 4749
gen 4750
mp 3998 4003 4751
intro 4752
dne 4753
mp 579 2795 4754
intro 4755
gen 4756
mp 146 2795 4757
intro 4758
dne 4759
intro 4760
intro 4761
intro 4762
gen 4763
gen 4764
gen 4765
gen 4766
gen 4767
mp 2702 4389 4768
intro 4769
imp 3343 379
all 4771
all 4772
= 316 3352
imp 4774 89
all 4775
imp 4776 89
+ 3357 127
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 4785 89
imp 4773 4786
imp 4787 89
imp 4788 89
imp 270 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
= 8 317
imp 4798 89
all 4799
imp 4800 89
imp 4801 2637
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 1506 4806
imp 4797 4807
all 4808
all 4809
imp 2646 4810
all 4811
imp 3020 1170
imp 4813 89
imp 4814 89
imp 270 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 445 2634
all 4824
imp 4825 89
imp 1625 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 1506 4831
imp 4823 4832
all 4833
all 4834
ind 2646
= 2 0
imp 4837 89
all 4838
imp 4839 89
imp 2994 1170
imp 4841 89
imp 4842 89
imp 270 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 1552
all 4852
imp 4853 89
imp 4840 4854
imp 4855 89
spec 4829 0 2795
spec 112 0 2795
mp 4840 2795 4858
imp 2954 1170
imp 4860 89
imp 4861 89
imp 270 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 1182
spec 1184 127 2795
spec 4871 1 4872
mp 4851 4873 2795
subst 2378 1 51 4874 3758
subst 2634 51 1 4875 2795
intro 4876
gen 4877
mp 4853 4859 4878
intro 4879
mp 4856 4857 4880
intro 4881
intro 4882
= 70 51
imp 4884 89
all 4885
imp 4886 89
spec 2371 5 2795
imp 4851 1182
spec 1184 17 2795
spec 4889 1 4890
mp 4823 4891 2795
subst 1705 1 51 4892 2795
mp 4887 4888 4893
mp 2485 4883 4894
intro 4895
intro 4896
gen 4897
gen 4898
mp 4835 4836 4899
imp 2384 2567
imp 4901 89
imp 4902 89
all 4903
spec 2602 5 2795
mp 2486 4905 2795
= 142 1
imp 3837 4907
all 4908
imp 4909 89
imp 3823 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
= 348 127
imp 4916 89
all 4917
imp 665 3719
imp 3719 665
imp 4920 89
imp 4919 4921
spec 2610 1 2795
spec 2609 142 4923
mp 2384 4924 2795
mp 2713 4925 2795
mp 4919 2795 2795
intro 4927
intro 4928
mp 4922 4926 4929
intro 4930
dne 4931
= 848 2725
imp 4933 89
all 4934
imp 4935 89
+ 2730 142
= 17 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 2721 4945
imp 4946 89
imp 4947 89
imp 270 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
= 70 271
imp 4957 89
all 4958
imp 4959 89
imp 1506 4960
imp 3871 4961
= 575 291
imp 4963 89
all 4964
imp 4965 89
imp 1705 4966
imp 3837 4967
all 4968
spec 2632 1 2795
spec 2631 142 4970
mp 2384 4971 2795
spec 4969 315 4972
spec 4962 5 4973
mp 4956 4974 2795
imp 1931 1964
spec 1843 1 2795
spec 1842 17 4977
spec 4976 5 4978
mp 709 4979 2795
mp 579 4980 2795
mp 602 4975 4981
mp 665 4932 4982
subst 786 1 142 4983 2795
imp 3889 3492
all 4985
imp 4986 89
imp 3875 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4016 4484
imp 4993 89
imp 4994 89
imp 270 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
= 127 3503
imp 5004 89
imp 5003 5005
imp 5006 89
imp 5007 89
all 5008
= 2722 3263
imp 5010 89
all 5011
imp 5012 89
+ 3268 345
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5013 5019
imp 5020 89
imp 5021 89
imp 3847 5022
imp 5023 89
imp 5024 89
imp 270 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 5 3517
imp 5034 89
imp 4086 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 3935 5040
imp 1026 3091
all 5042
all 5043
imp 5044 1198
imp 5045 89
imp 5046 89
imp 270 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 3165 1232
imp 5056 89
imp 5057 89
imp 270 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
* 1 363
= 5 5067
imp 5068 89
imp 5066 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5055 5074
all 5075
spec 1254 345 2795
spec 5076 142 5077
spec 5041 17 5078
mp 5033 5079 2795
= 271 1
imp 3454 5081
all 5082
imp 5083 89
imp 3939 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
= 8 291
imp 5090 89
all 5091
imp 5092 89
imp 5093 3942
imp 5094 89
imp 5095 89
all 5096
= 8 363
imp 5098 89
all 5099
imp 5100 89
imp 3975 4907
all 5102
imp 5103 89
imp 5101 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 1705 5109
imp 4086 5110
= 8 415
imp 5112 89
all 5113
imp 5114 89
imp 4712 2634
all 5116
imp 5117 89
imp 5115 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 1506 5123
imp 4141 5124
all 5125
spec 5126 5 2795
spec 5111 1 5127
mp 5003 5128 2795
= 348 142
imp 5130 89
all 5131
spec 577 1 2795
= 363 208
imp 5134 89
all 5135
= 291 0
imp 5137 89
spec 213 291 2795
= 0 291
= 249 363
imp 5141 89
all 5142
imp 5143 89
spec 3747 291 3748
= 255 363
imp 5146 89
all 5147
imp 5148 89
= 249 254
imp 5150 89
all 5151
imp 5152 89
imp 2376 253
imp 5153 5154
imp 123 253
imp 566 5156
all 5157
spec 140 51 2795
spec 5158 254 5159
spec 5155 291 5160
spec 117 51 2795
mp 5153 5161 5162
= 59 415
imp 5164 89
all 5165
imp 5166 89
= 1 363
imp 2377 5168
imp 5167 5169
all 5170
imp 5171 89
imp 5149 5172
mp 5149 2795 2795
intro 5174
intro 5175
mp 5173 2795 5176
intro 5177
dne 5178
mp 5149 5163 5179
mp 5144 5145 5180
refl 291
law 5182
subst 5168 291 0 2795 5183
mp 5140 5181 5184
intro 5185
mp 5138 5139 5186
= 163 17
* 163 208
= 5189 235
* 161 208
* 127 208
= 5191 5192
= 161 127
imp 5193 5194
* 1294 208
= 5196 236
= 1294 5
imp 5197 5198
all 5199
spec 244 163 2795
spec 5200 17 5201
spec 5195 1 5202
* 161 1
= 5204 575
* 161 415
= 5206 1
* 4624 5
* 17 363
* 415 142
* 5210 17
= 5211 1
= 3559 1
subst 5213 345 5209 2795 2795
= 5211 3519
refl 5208
law 5216
subst 5215 4624 271 2795 5217
subst 5212 394 5209 5214 5218
* 127 363
* 5 5220
= 1 5211
* 5220 5
* 3347 17
= 5224 1
* 127 364
* 17 415
* 142 5227
= 5228 1
* 5 127
* 5230 363
* 1397 1
* 17 1103
= 5232 5233
spec 3530 127 3531
spec 5234 363 5235
* 163 363
* 1 415
= 5206 5238
* 1 142
= 1103 5240
spec 66 127 2795
spec 5241 5 5242
refl 5237
law 5244
subst 5239 163 5230 5243 5245
= 1 5206
* 142 70
= 5204 5248
* 346 1
* 345 59
= 5250 5251
all 5252
spec 86 127 2795
spec 5253 5 5254
spec 5249 363 5255
subst 5247 5237 5226 5256 5245
subst 5229 5237 5231 5246 5257
subst 5229 5231 5221 5236 5258
* 127 2199
* 415 17
* 142 5261
= 5262 1103
= 3178 5238
spec 66 363 2795
spec 5264 5 5265
refl 5260
law 5267
subst 5263 2199 364 5266 5268
* 3347 1
* 142 3178
= 5270 5271
spec 5253 363 5254
spec 5272 5 5273
subst 5225 5260 5226 5269 5274
subst 5225 5226 5221 5259 5275
spec 5264 127 5265
subst 5215 4624 5220 5277 5217
subst 5212 5223 5221 5276 5278
subst 5222 5208 5221 5279 5217
subst 5207 5231 5221 5236 5246
subst 5207 5221 5208 5280 5281
subst 5207 5208 5209 5219 5282
subst 5205 363 208 2795 5283
mp 5190 5203 5284
mp 5188 2795 5285
intro 5286
gen 5287
mp 5136 5187 5288
intro 5289
dne 5290
mp 1503 5133 5291
intro 5292
mp 579 2795 5293
intro 5294
gen 5295
mp 5132 2795 5296
intro 5297
dne 5298
mp 1506 5129 5299
= 8 2714
imp 5301 89
all 5302
imp 5303 89
= 291 1
imp 3975 5305
all 5306
imp 5307 89
imp 5304 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
= 7 3260
imp 5314 89
all 5315
imp 5316 89
imp 3457 1198
imp 5318 89
imp 5319 89
imp 270 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 5081
all 5329
imp 5330 89
imp 5317 5331
imp 5332 89
spec 5311 208 2795
spec 190 1 2795
spec 189 271 5335
mp 5093 5336 2795
mp 5317 2795 5337
imp 4195 89
all 5339
imp 4712 89
all 5341
imp 5342 89
spec 1068 363 2795
spec 5343 5 5344
= 291 5
= 363 1
* 2168 345
= 5348 1
* 2168 5
= 5350 1
imp 3343 3215
all 5352
all 5353
= 848 3352
imp 5355 89
all 5356
imp 5357 89
+ 3357 142
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 89
imp 5354 5367
imp 5368 89
imp 5369 89
imp 270 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
* 127 3075
s 5379
+ 5380 1
= 5381 3352
imp 5382 89
all 5383
imp 5384 89
+ 3357 5379
= 17 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
imp 5354 5394
imp 5395 89
imp 5396 89
imp 270 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 2718 4217
all 5406
all 5407
* 142 3146
s 5409
+ 5410 1
= 5411 2725
imp 5412 89
all 5413
imp 5414 89
+ 2730 5409
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 5408 5424
imp 5425 89
imp 5426 89
imp 270 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 316 2725
imp 5436 89
all 5437
imp 5438 89
+ 2730 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 5408 5448
imp 5449 89
imp 5450 89
imp 270 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
= 2169 1
imp 5459 5460
imp 5435 5461
v n16
* 5 5463
s 5464
+ 5465 1
= 5466 297
imp 5467 89
all 5468
imp 5469 89
+ 302 5464
= 142 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 290 5478
imp 3256 5479
all 5480
all 5481
imp 5482 3277
imp 5483 89
imp 5484 89
imp 270 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5482 3860
imp 5494 89
imp 5495 89
imp 270 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 119
imp 5493 5505
all 5506
v n17
* 5 5508
s 5509
+ 5510 1
= 5511 297
imp 5512 89
all 5513
imp 5514 89
+ 302 5509
= 142 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5522 89
imp 290 5523
imp 1213 5524
all 5525
all 5526
imp 5527 1268
imp 5528 89
imp 5529 89
imp 270 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5527 1232
imp 5539 89
imp 5540 89
imp 270 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 119
imp 5538 5550
all 5551
all 5552
spec 1284 415 2795
spec 5553 183 5554
spec 5507 5238 5555
spec 5462 5 5556
imp 4220 3401
imp 5558 89
imp 5559 89
imp 270 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
* 127 3146
s 5569
+ 5570 1
= 5571 2725
imp 5572 89
all 5573
imp 5574 89
+ 2730 5569
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 89
imp 5408 5584
imp 5585 89
imp 5586 89
imp 270 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5568 5595
imp 275 5479
all 5597
all 5598
imp 5599 333
imp 5600 89
imp 5601 89
imp 270 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 1026 5479
all 5611
all 5612
* 127 3199
s 5614
+ 5615 1
= 5616 1035
imp 5617 89
all 5618
imp 5619 89
+ 1040 5614
= 17 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5620 5626
imp 5627 89
imp 5628 89
imp 5613 5629
imp 5630 89
imp 5631 89
imp 270 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5610 5640
all 5641
spec 1063 415 2795
spec 5642 17 5643
spec 5596 1 5644
mp 4195 5645 2795
mp 5405 5557 5646
mp 5378 5647 2795
* 1 2168
= 3231 5649
spec 66 415 2795
spec 5650 1 5651
subst 5351 5238 5 5648 5652
= 5348 3231
imp 5568 3492
spec 5655 1 2795
mp 4195 5656 2795
refl 5210
law 5658
subst 5654 142 1 5657 5659
subst 5349 3178 5 5653 5660
= 1 5348
subst 5662 5210 291 2795 5659
subst 5347 5210 5 5661 5663
mp 5346 2795 5664
intro 5665
gen 5666
mp 5340 5345 5667
intro 5668
dne 5669
intro 5670
gen 5671
mp 5330 5338 5672
intro 5673
mp 5333 5334 5674
intro 5675
intro 5676
mp 3941 2795 2795
intro 5678
intro 5679
mp 5094 2795 5680
intro 5681
dne 5682
mp 3941 5677 5683
intro 5684
mp 5093 2795 2795
intro 5686
intro 5687
mp 5094 2795 5688
intro 5689
dne 5690
mp 5093 5685 5691
intro 5692
mp 5095 5693 2795
mp 5313 2795 5694
intro 5695
gen 5696
mp 5097 5300 5697
intro 5698
dne 5699
intro 5700
mp 5004 2795 2795
intro 5702
intro 5703
mp 5006 2795 5704
intro 5705
dne 5706
mp 5004 5701 5707
intro 5708
mp 5003 2795 2795
intro 5710
intro 5711
mp 5006 2795 5712
intro 5713
dne 5714
mp 5003 5709 5715
intro 5716
mp 5007 5717 2795
mp 5089 2795 5718
intro 5719
gen 5720
mp 5009 5080 5721
intro 5722
dne 5723
mp 4992 2795 5724
intro 5725
gen 5726
mp 4918 4984 5727
intro 5728
dne 5729
intro 5730
mp 709 2795 2795
intro 5732
intro 5733
mp 4901 2795 5734
intro 5735
dne 5736
mp 709 5731 5737
intro 5738
mp 2384 2795 2795
intro 5740
intro 5741
mp 4901 2795 5742
intro 5743
dne 5744
mp 2384 5739 5745
intro 5746
mp 4902 5747 2795
mp 4915 2795 5748
intro 5749
gen 5750
mp 4904 4906 5751
intro 5752
dne 5753
mp 4806 2795 5754
intro 5755
= 2 315
imp 5757 89
all 5758
imp 5759 89
imp 4870 1552
all 5761
imp 5762 89
imp 5760 5763
imp 5764 89
spec 4804 0 2795
spec 112 183 2795
mp 5760 2795 5767
imp 530 2184
all 5769
all 5770
imp 5771 1170
imp 5772 89
imp 5773 89
imp 270 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 1182
spec 1184 142 2795
spec 5783 1 5784
mp 4870 5785 2795
subst 2378 1 51 5786 3758
subst 2634 51 1 5787 2795
intro 5788
gen 5789
mp 5762 5768 5790
intro 5791
mp 5765 5766 5792
intro 5793
mp 4806 2795 5794
intro 5795
mp 2486 5756 5796
intro 5797
dne 5798
intro 5799
intro 5800
gen 5801
gen 5802
intro 5803
gen 5804
mp 4812 4900 5805
intro 5806
gen 5807
mp 2649 4770 5808
intro 5809
imp 1209 2627
all 5811
imp 2629 5812
all 5813
imp 1705 579
imp 1181 5815
all 5816
ind 2629
= 575 51
imp 5819 89
all 5820
imp 5821 89
imp 2377 1638
imp 786 5823
all 5824
imp 5825 89
imp 3705 5826
imp 5827 89
spec 2613 17 2795
mp 5828 5829 2795
imp 4823 1182
spec 1184 5 2795
spec 5831 1 5832
mp 1181 5833 2795
subst 1959 1 51 5834 2795
mp 5822 5830 5835
intro 5836
dne 5837
intro 5838
intro 5839
gen 5840
mp 5817 5818 5841
imp 2656 3401
imp 5843 89
imp 5844 89
imp 270 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
= 5 5240
imp 5854 89
imp 5853 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 4797 5860
imp 1026 431
all 5862
all 5863
imp 5864 1198
imp 5865 89
imp 5866 89
imp 270 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 2814 1232
imp 5876 89
imp 5877 89
imp 270 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
* 1 345
= 5 5887
imp 5888 89
imp 5886 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5875 5894
all 5895
spec 1254 17 2795
spec 5896 5 5897
spec 5861 1 5898
mp 1209 5899 2795
imp 5132 89
* 5 142
= 348 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 5901
imp 5901 5906
imp 5908 89
imp 5907 5909
imp 1871 1982
all 5911
imp 1885 665
imp 665 1885
imp 5914 89
imp 5913 5915
imp 5916 89
imp 2031 5917
spec 2625 1 2795
spec 2624 127 5919
spec 5918 142 5920
= 396 17
imp 5922 89
all 5923
imp 5924 89
= 59 291
imp 5926 89
all 5927
imp 5928 89
= 1 271
imp 2377 5930
imp 5929 5931
all 5932
imp 5933 89
imp 3693 5934
mp 5933 2795 2795
intro 5936
intro 5937
mp 5935 2795 5938
intro 5939
dne 5940
spec 5932 1 5941
mp 1871 5942 2795
mp 2377 5943 2795
subst 709 1 345 5944 2795
mp 5925 2795 5945
intro 5946
dne 5947
intro 5948
intro 5949
gen 5950
mp 5912 5921 5951
mp 5907 2795 2795
intro 5953
intro 5954
mp 5910 5952 5955
intro 5956
dne 5957
subst 2829 5 1244 2795 2795
mp 5906 5958 5959
mp 5901 2795 5960
intro 5961
= 396 345
imp 5963 89
all 5964
imp 5965 89
imp 2829 5966
imp 5853 5967
spec 5968 1 2795
mp 1243 5969 2795
mp 1963 5970 2795
mp 5901 2795 5971
intro 5972
mp 2763 5962 5973
intro 5974
dne 5975
intro 5976
mp 1245 2795 2795
intro 5978
intro 5979
mp 1247 2795 5980
intro 5981
dne 5982
mp 1245 5977 5983
intro 5984
mp 1243 2795 2795
intro 5986
intro 5987
mp 1247 2795 5988
intro 5989
dne 5990
mp 1243 5985 5991
intro 5992
mp 1248 5993 2795
mp 5901 2795 5994
intro 5995
gen 5996
mp 1250 5900 5997
intro 5998
dne 5999
intro 6000
intro 6001
gen 6002
intro 6003
gen 6004
mp 5814 5842 6005
intro 6006
gen 6007
gen 6008
mp 2633 5810 6009
intro 6010
imp 1893 602
imp 602 1893
imp 6013 89
imp 6012 6014
imp 665 1182
imp 602 6016
all 6017
* 127 142
= 59 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 709
imp 709 6023
imp 6025 89
imp 6024 6026
imp 6027 89
imp 6018 6028
= 59 161
imp 6030 89
all 6031
imp 6032 89
imp 6033 786
imp 786 6033
imp 6035 89
imp 6034 6036
imp 6037 89
imp 2031 6038
all 6039
spec 2043 5 2795
spec 6040 17 6041
spec 6029 1 6042
mp 2617 6043 2795
mp 6012 2795 2795
intro 6045
intro 6046
mp 6015 6044 6047
intro 6048
dne 6049
= 575 1244
spec 66 17 2795
spec 6051 5 6052
subst 1506 69 3508 6053 2795
mp 1893 6050 6054
intro 6055
mp 2618 2795 6056
= 1 646
refl 69
law 6059
subst 6058 69 3508 6053 6060
= 70 163
imp 6062 89
all 6063
imp 6064 89
imp 1935 6065
spec 586 1 2795
spec 585 5 6067
spec 6066 17 6068
mp 602 6069 2795
subst 1506 3508 69 6061 6070
intro 6071
mp 2619 6057 6072
intro 6073
intro 6074
gen 6075
gen 6076
gen 6077
mp 2626 6011 6078
intro 6079
= 51 1
imp 6081 89
imp 2376 6082
spec 204 51 2795
spec 6083 1 6084
mp 2376 2795 2795
intro 6086
intro 6087
mp 2383 2795 6088
intro 6089
dne 6090
mp 2376 6085 6091
subst 2378 1 51 2795 3758
mp 6081 6092 6093
intro 6094
spec 2371 1 2795
mp 1992 6096 2795
mp 1182 6095 6097
intro 6098
intro 6099
gen 6100
mp 2614 6080 6101
intro 6102
mp 2381 2795 2795
intro 6104
intro 6105
mp 2383 2795 6106
intro 6107
dne 6108
spec 2380 5 6109
mp 1506 6110 2795
= 51 5
spec 6083 5 6084
mp 2495 2795 2795
intro 6114
intro 6115
mp 2575 2795 6116
intro 6117
dne 6118
mp 2495 6113 6119
subst 1657 5 51 2795 3752
mp 6112 6120 6121
intro 6122
mp 2486 6111 6123
intro 6124
mp 2604 2795 6125
spec 92 5 2795
subst 1705 5 1 2795 6127
intro 6128
mp 1979 6126 6129
intro 6130
intro 6131
intro 6132
gen 6133
gen 6134
mp 2611 6103 6135
intro 6136
imp 414 2602
all 6138
all 6139
imp 2857 2602
spec 6139 208 2795
spec 6141 1 6142
mp 2853 6143 2915
gen 6144
intro 6145
all 6141
imp 6139 6147
all 6148
imp 1911 2602
all 6150
ind 6139
mp 6151 6152 2949
spec 2414 1 2795
imp 6082 2376
imp 253 6155
spec 225 51 2795
spec 6156 1 6157
mp 206 2795 3772
intro 6159
mp 3740 3745 6160
mp 253 6158 6161
refl 51
law 6163
subst 1182 51 1 2795 6164
mp 1182 2795 6165
intro 6166
mp 6082 6162 6167
mp 2376 6154 6168
mp 2385 6169 2795
imp 4904 89
imp 512 2602
spec 6172 1 2795
mp 414 6173 2795
mp 2376 6085 2795
mp 6081 6175 6093
intro 6176
mp 2377 6174 6177
imp 786 89
imp 2384 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
spec 6182 1 2795
imp 1705 1506
imp 1935 6186
spec 1842 5 4977
spec 6187 17 6188
mp 602 6189 2795
mp 1935 6190 2795
mp 709 5740 6191
intro 6192
mp 4902 6185 6193
intro 6194
intro 6195
mp 602 2795 2795
intro 6197
intro 6198
mp 2597 2795 6199
intro 6200
dne 6201
mp 602 6196 6202
intro 6203
mp 2597 2795 5742
intro 6205
dne 6206
mp 2384 6204 6207
intro 6208
mp 2598 6209 2795
mp 6184 2795 6210
intro 6211
gen 6212
mp 2600 6178 6213
intro 6214
dne 6215
intro 6216
mp 414 2795 2795
intro 6218
intro 6219
mp 2405 2795 6220
intro 6221
dne 6222
mp 414 6217 6223
intro 6224
mp 2405 2795 6088
intro 6226
dne 6227
mp 2376 6225 6228
intro 6229
mp 2406 2795 2795
intro 6231
intro 6232
mp 2408 2795 6233
intro 6234
dne 6235
mp 2406 6230 6236
intro 6237
mp 2408 2795 6199
intro 6239
dne 6240
mp 602 6238 6241
intro 6242
mp 2409 6243 2795
mp 6171 2795 6244
intro 6245
gen 6246
mp 2411 6170 6247
intro 6248
dne 6249
mp 2601 2795 6250
intro 6251
imp 92 89
imp 2384 6253
imp 6254 89
spec 2599 1 2795
spec 92 1 2795
mp 92 5740 6257
intro 6258
mp 6255 6256 6259
intro 6260
mp 2601 2795 6261
intro 6262
mp 2385 6252 6263
intro 6264
dne 6265
mp 2601 2795 6266
intro 6267
* 254 1
= 6269 5
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 2596 6274
imp 6275 89
spec 2599 254 2795
mp 2596 2795 2795
spec 102 254 2795
subst 6273 0 1 3759 6279
mp 6273 6278 6280
intro 6281
mp 6276 6277 6282
intro 6283
mp 2601 2795 6284
intro 6285
mp 207 6268 6286
intro 6287
dne 6288
intro 6289
intro 6290
imp 1570 2602
spec 6292 1 2795
mp 512 6293 3805
intro 6294
gen 6295
mp 6139 6291 6296
intro 6297
gen 6298
intro 6299
gen 6300
mp 6149 6153 6301
mp 6140 6146 6302
mp 2603 6137 6303
intro 6304
= 8 51
imp 6306 89
all 6307
imp 6308 89
imp 2589 89
imp 6309 6310
imp 2376 6311
all 6312
s 254
+ 6314 1
* 254 254
= 6315 6316
imp 6317 89
all 6318
imp 6319 89
= 6315 2436
imp 6321 89
all 6322
imp 6323 89
imp 219 6310
imp 2376 6325
all 6326
imp 6327 2596
imp 6324 6328
imp 2585 6329
spec 2580 254 2795
spec 6330 51 6331
+ 254 0
= 6333 254
spec 2583 0 2795
= 6333 1
+ 51 51
= 1 6337
= 6337 1
+ 51 0
s 6340
= 6341 208
add0 51
law 6343
refl 6341
law 6345
subst 6342 6340 51 6344 6346
addS 51 0
law 6348
subst 6339 6341 254 6347 6349
refl 6337
law 6351
subst 6338 6337 254 6350 6352
refl 254
law 6354
subst 2590 254 6337 6353 6355
+ 6337 0
add0 6337
law 6358
+ 1 0
= 6333 6360
refl 6333
law 6362
subst 6361 254 6337 6353 6363
subst 6336 6357 6337 6359 6364
subst 6336 6337 254 6356 6365
mp 6334 6335 6366
intro 6367
mp 2585 6332 6368
+ 6314 51
= 6370 6316
spec 6318 51 2795
= 6370 1
+ 51 6337
+ 51 6374
= 1 6316
= 6316 1
* 6337 6337
= 6378 1
+ 6337 6337
+ 6337 1
+ 51 249
= 6381 6382
+ 51 5
+ 6384 1
+ 51 8
= 6385 6386
all 6387
spec 23 51 2795
spec 6388 51 6389
spec 6383 6337 6390
* 51 6337
+ 6392 6392
= 6393 1
+ 6337 6392
= 6395 6381
= 6392 1
+ 2422 2422
= 6398 1
+ 51 2422
= 6400 249
spec 56 51 2795
refl 6400
law 6403
subst 6401 2422 51 6402 6404
+ 1 2422
= 6398 6406
refl 6398
law 6408
subst 6407 2422 51 6402 6409
subst 6399 6400 6337 6405 6410
* 51 249
+ 2422 55
= 6412 6413
* 51 8
+ 256 55
= 6415 6416
all 6417
spec 74 51 2795
spec 6418 51 6419
spec 6414 51 6420
subst 6397 6398 6337 6411 6421
refl 6395
law 6423
subst 6396 6392 6337 6422 6424
+ 1 6392
= 6393 6426
refl 6393
law 6428
subst 6427 6392 6337 6422 6429
subst 6394 6395 6380 6425 6430
* 6337 1
+ 55 55
= 6432 6433
* 6384 1
+ 55 59
= 6435 6436
all 6437
spec 80 51 2795
spec 6438 51 6439
spec 6434 6337 6440
subst 6379 6393 6380 6431 6441
subst 6379 6380 6375 6391 6442
* 6337 254
= 6444 6432
refl 6444
law 6446
subst 6445 254 6337 6353 6447
* 1 254
= 6316 6449
refl 6316
law 6451
subst 6450 254 6337 6353 6452
subst 6377 6444 6378 6448 6453
subst 6377 6378 6375 6443 6454
subst 6376 6316 6375 6455 6452
+ 6374 51
= 6457 1
+ 6337 51
+ 51 6459
= 6460 249
spec 6383 51 6390
refl 6460
law 6463
subst 6461 6459 6374 6462 6464
+ 6374 1
+ 51 6381
= 6466 6467
spec 6388 6337 6389
spec 6468 51 6469
subst 6458 6460 6375 6465 6470
+ 1 51
= 6370 6472
= 6314 1
s 6337
= 1 6459
= 6459 1
s 6357
= 6478 208
refl 6478
law 6480
subst 6479 6357 6337 6359 6481
addS 6337 0
law 6483
subst 6477 6478 6475 6482 6484
refl 6459
law 6486
subst 6476 6459 6475 6485 6487
= 6314 208
refl 6314
law 6490
subst 6489 254 6337 6353 6491
subst 6474 6475 6459 6488 6492
subst 6474 6459 6374 6462 6493
refl 6370
law 6495
subst 6473 6314 6374 6494 6496
subst 6373 6457 6375 6471 6497
subst 6373 6375 6316 6456 6498
mp 6371 6372 6499
intro 6500
mp 6320 6369 6501
= 255 51
imp 6503 89
all 6504
imp 6505 89
spec 196 51 2795
imp 123 2376
imp 2495 6508
all 6509
spec 140 254 2795
spec 6510 1 6511
spec 6509 51 6512
mp 2376 6513 2795
mp 6309 6514 2795
mp 6506 6507 6515
intro 6516
intro 6517
intro 6518
gen 6519
mp 6313 6502 6520
mp 2596 6305 6521
intro 6522
= 2442 142
imp 6524 89
all 6525
imp 6526 89
= 848 2436
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6527 6532
imp 6533 89
imp 6534 123
all 6535
imp 6536 2567
imp 2376 6537
all 6538
imp 6539 89
imp 2495 6540
imp 6541 89
imp 2576 6542
imp 6542 2576
imp 6544 89
imp 6543 6545
spec 2565 5 2795
mp 6544 2795 2795
intro 6548
intro 6549
mp 6546 6547 6550
intro 6551
dne 6552
imp 598 6179
imp 2376 6554
spec 6555 1 2795
mp 2376 6556 2795
imp 2935 89
imp 6558 598
spec 2432 5 2795
spec 6559 1 6560
imp 6534 89
all 6562
spec 2483 17 2795
= 848 142
imp 6565 89
all 6566
imp 6567 89
spec 196 127 2795
* 315 315
+ 6570 1
= 6571 142
imp 6572 89
all 6573
imp 6574 89
= 848 6570
imp 6576 89
all 6577
imp 6578 89
* 317 317
= 2722 6580
imp 6581 89
all 6582
imp 6583 89
+ 6580 1
= 6585 5
imp 6586 89
all 6587
imp 6588 89
= 2722 5
imp 6590 89
all 6591
imp 6592 89
imp 6589 6593
imp 6584 6594
= 4017 17
imp 6596 89
all 6597
imp 6598 89
= 4017 5
imp 6600 89
all 6601
imp 6602 89
imp 123 6603
imp 6599 6604
all 6605
* 183 183
spec 140 315 2795
spec 6606 6607 6608
spec 6595 127 6609
mp 6579 6610 2795
= 6571 637
imp 6612 89
all 6613
imp 6614 89
= 6585 2531
imp 6616 89
all 6617
imp 6618 89
= 2532 5
imp 6620 89
all 6621
imp 6622 89
imp 6623 6589
imp 6619 6624
* 849 849
+ 6626 1
= 6627 17
imp 6628 89
all 6629
imp 6630 89
= 6627 5
imp 6632 89
all 6633
imp 6634 89
imp 123 6635
imp 6631 6636
all 6637
* 1 1
spec 140 6607 2795
spec 6638 6639 6640
spec 6625 127 6641
= 848 17
imp 6643 89
all 6644
imp 6645 89
= 848 5
imp 6647 89
all 6648
imp 6649 89
= 6585 69
imp 6651 89
all 6652
imp 6653 89
imp 6650 6654
imp 6646 6655
= 2722 127
imp 6657 89
all 6658
imp 6659 89
* 849 17
+ 6661 1
= 6662 163
imp 6663 89
all 6664
imp 6665 89
imp 123 6666
imp 6660 6667
all 6668
= 4017 127
imp 6670 89
all 6671
imp 6672 89
* 1022 17
+ 6674 1
= 6675 163
imp 6676 89
all 6677
imp 6678 89
imp 123 6679
imp 6673 6680
all 6681
all 6682
spec 172 183 2795
spec 6683 1 6684
spec 6669 183 6685
spec 6656 1 6686
imp 136 6650
imp 2504 6688
= 2722 17
imp 6690 89
all 6691
imp 6692 89
imp 123 6593
imp 6693 6694
all 6695
spec 140 183 2795
spec 6696 5 6697
spec 6689 1 6698
mp 2931 6699 2795
= 2442 345
imp 6701 89
all 6702
imp 6703 89
= 2722 2436
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6704 6709
imp 6710 89
imp 6711 136
spec 6712 1 2795
mp 6534 6713 2795
mp 123 6700 6714
mp 2935 6687 6715
mp 2935 6716 6715
mp 6615 6642 6717
mp 6527 2795 2795
intro 6719
intro 6720
mp 6533 2795 6721
intro 6722
dne 6723
mp 6527 6718 6724
mp 6575 6611 6725
mp 6568 6569 6726
mp 89 2795 6727
intro 6728
gen 6729
mp 6563 6564 6730
intro 6731
dne 6732
intro 6733
mp 2430 6561 6734
mp 219 6557 6735
mp 709 6736 2795
intro 6737
intro 6738
intro 6739
gen 6740
mp 6539 6114 6741
intro 6742
mp 6542 6553 6743
intro 6744
intro 6745
intro 6746
gen 6747
gen 6748
mp 2581 6523 6749
intro 6750
mp 2376 2795 6091
imp 2547 89
all 6753
spec 2483 5 2795
imp 2935 2385
imp 3705 6756
imp 1705 6757
spec 2499 5 2795
spec 6758 17 6759
mp 1935 6760 2795
mp 2495 6761 2795
= 316 183
imp 6763 89
all 6764
imp 6765 89
imp 201 2935
imp 6766 6767
imp 123 6650
imp 6646 6769
all 6770
spec 140 6 2795
spec 6771 208 6772
spec 6768 17 6773
imp 136 3800
spec 190 5 2795
spec 6775 1 6776
imp 6534 136
spec 6778 1 2795
mp 2547 6779 2795
mp 123 6777 6780
mp 188 6774 6781
imp 6534 1570
spec 2529 17 2795
mp 3705 2795 2795
intro 6785
intro 6786
mp 5827 2795 6787
intro 6788
dne 6789
mp 3705 6784 6790
spec 6783 1 6791
mp 2547 6792 2795
mp 512 6782 6793
mp 1004 6762 6794
mp 5828 6795 2795
mp 89 2795 6796
intro 6797
gen 6798
mp 6754 6755 6799
intro 6800
dne 6801
intro 6802
intro 6803
intro 6804
gen 6805
mp 2557 6752 6806
intro 6807
intro 6808
mp 2561 2795 6809
mp 2376 6154 2795
mp 2385 6811 2795
imp 6711 123
all 6813
imp 6814 6179
imp 2376 6815
spec 6816 1 2795
spec 2402 1 2795
spec 2401 17 6818
= 64 17
spec 707 5 2795
= 3508 1
= 1 69
refl 59
law 6824
subst 6823 59 64 3522 6825
subst 6822 59 17 2795 6826
mp 6820 6821 6827
intro 6828
mp 709 6819 6829
= 0 17
spec 3747 17 3748
spec 5155 17 5160
mp 5153 6833 5162
mp 3705 6834 2795
mp 782 6832 6835
subst 1638 17 0 2795 4008
mp 6831 6836 6837
intro 6838
mp 1854 6830 6839
mp 206 6840 3772
intro 6841
mp 3740 3745 6842
mp 253 6158 6843
imp 2935 1553
spec 204 5 2795
spec 6845 17 6846
mp 1004 6847 2795
= 70 17
spec 53 5 2795
subst 6849 51 1 6093 6850
subst 6823 59 5 6851 6825
subst 1552 59 17 2795 6852
mp 1799 6848 6853
intro 6854
mp 1182 6855 6165
intro 6856
mp 6082 6844 6857
mp 2376 6817 6858
= 2532 142
imp 6860 89
all 6861
imp 6862 89
* 127 127
+ 6864 1
= 6865 345
imp 6866 89
all 6867
imp 6868 89
imp 6869 6712
= 2532 271
imp 6871 89
all 6872
imp 6873 89
= 2442 271
imp 6875 89
all 6876
imp 6877 89
= 4017 2436
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6878 6883
imp 6884 89
imp 6885 123
imp 6874 6886
all 6887
spec 2551 127 2795
spec 6888 5 6889
spec 6870 1 6890
all 1573
imp 6892 89
= 2532 646
imp 6894 89
all 6895
imp 6896 89
= 6865 1536
imp 6898 89
all 6899
imp 6900 89
+ 1536 1
= 6902 5
imp 6903 89
all 6904
imp 6905 89
= 6865 5
imp 6907 89
all 6908
imp 6909 89
imp 6906 6910
imp 6901 6911
* 142 142
+ 6913 1
= 6914 17
imp 6915 89
all 6916
imp 6917 89
= 6914 5
imp 6919 89
all 6920
imp 6921 89
imp 123 6922
imp 6918 6923
all 6924
spec 140 637 2795
spec 6925 69 6926
spec 6912 127 6927
= 25 17
imp 6929 89
all 6930
imp 6931 89
= 128 142
imp 6933 89
all 6934
imp 6935 89
= 6865 1101
imp 6937 89
all 6938
imp 6939 89
imp 136 6940
imp 6936 6941
= 143 345
imp 6943 89
all 6944
imp 6945 89
= 162 346
imp 6947 89
all 6948
imp 6949 89
imp 123 6950
imp 6946 6951
all 6952
+ 3671 1
= 6954 163
imp 6955 89
all 6956
imp 6957 89
imp 123 6958
imp 4150 6959
all 6960
all 6961
spec 172 5 2795
spec 6962 17 6963
spec 6953 5 6964
spec 6942 5 6965
imp 132 89
imp 920 89
imp 6968 661
spec 221 17 2795
spec 6969 5 6970
mp 6967 6971 2795
mp 672 6966 6972
spec 107 5 2795
mp 6932 6973 6974
mp 6897 6928 6975
= 69 127
= 646 1
imp 6978 6906
spec 125 69 2795
spec 6979 127 6980
mp 6977 6981 2795
mp 6893 6976 6982
mp 6863 6891 6983
mp 6534 6984 2795
intro 6985
gen 6986
mp 6536 6859 6987
mp 709 6988 6829
mp 89 2795 6989
intro 6990
all 6778
spec 6816 5 2795
mp 2495 6993 2795
= 6865 142
imp 6995 89
all 6996
imp 6997 89
= 6914 345
imp 6999 89
all 7000
imp 7001 89
imp 6711 920
imp 7002 7003
spec 6888 17 6889
spec 7004 1 7005
= 6865 646
imp 7007 89
all 7008
imp 7009 89
= 6914 1536
imp 7011 89
all 7012
imp 7013 89
imp 6906 6922
imp 7014 7015
* 345 345
+ 7017 1
= 7018 17
imp 7019 89
all 7020
imp 7021 89
= 7018 5
imp 7023 89
all 7024
imp 7025 89
imp 123 7026
imp 7022 7027
all 7028
spec 140 2531 2795
spec 7029 69 7030
spec 7016 127 7031
= 128 127
imp 7033 89
all 7034
imp 7035 89
= 143 142
imp 7037 89
all 7038
imp 7039 89
= 6914 1101
imp 7041 89
all 7042
imp 7043 89
imp 920 7044
imp 7040 7045
= 4146 345
imp 7047 89
all 7048
imp 7049 89
= 6954 346
imp 7051 89
all 7052
imp 7053 89
imp 123 7054
imp 7050 7055
all 7056
+ 271 1
= 7058 127
imp 7059 89
all 7060
imp 7061 89
* 271 17
+ 7063 1
= 7064 163
imp 7065 89
all 7066
imp 7067 89
imp 123 7068
imp 7062 7069
all 7070
all 7071
spec 172 17 2795
spec 7072 17 7073
spec 7057 17 7074
spec 7046 5 7075
spec 107 17 2795
mp 7036 7076 7077
mp 132 7078 2795
mp 7010 7032 7079
mp 6893 7080 6982
mp 6998 7006 7081
mp 6534 7082 2795
intro 7083
gen 7084
mp 6992 6994 7085
mp 1935 7086 2795
mp 89 2795 7087
intro 7088
mp 215 6991 7089
intro 7090
dne 7091
mp 89 2795 7092
intro 7093
gen 7094
mp 601 2795 7095
intro 7096
dne 7097
intro 7098
mp 414 7099 6223
intro 7100
mp 2376 7101 6228
intro 7102
mp 2406 7103 6236
intro 7104
mp 602 7105 6241
intro 7106
mp 2409 7107 2795
mp 89 2795 7108
intro 7109
gen 7110
mp 2411 6812 7111
intro 7112
dne 7113
intro 7114
dne 7115
intro 7116
mp 2557 2795 2795
intro 7118
intro 7119
mp 2559 2795 7120
intro 7121
dne 7122
mp 2557 7117 7123
intro 7124
mp 2559 2795 6088
intro 7126
dne 7127
mp 2376 7125 7128
intro 7129
mp 2560 7130 2795
intro 7131
mp 2562 6810 7132
intro 7133
gen 7134
mp 2566 6751 7135
intro 7136
spec 2432 1 2795
spec 2431 5 7138
= 316 127
imp 7140 89
all 7141
imp 7142 89
spec 196 17 2795
+ 2436 1
= 7145 127
imp 7146 89
all 7147
imp 7148 89
= 848 6607
imp 7150 89
all 7151
imp 7152 89
+ 6607 1
= 7154 5
imp 7155 89
all 7156
imp 7157 89
imp 7158 6650
imp 7153 7159
* 208 208
spec 6696 7161 6697
spec 7160 17 7162
mp 2544 2795 2795
intro 7164
intro 7165
mp 2546 2795 7166
intro 7167
dne 7168
mp 2544 7163 7169
= 7145 2531
imp 7171 89
all 7172
imp 7173 89
= 7154 6864
imp 7175 89
all 7176
imp 7177 89
imp 6910 7158
imp 7178 7179
= 6571 17
imp 7181 89
all 7182
imp 7183 89
= 6571 5
imp 7185 89
all 7186
imp 7187 89
imp 123 7188
imp 7184 7189
all 7190
spec 140 7161 2795
spec 7191 637 7192
spec 7180 17 7193
= 7154 163
imp 7195 89
all 7196
imp 7197 89
imp 201 7198
imp 1004 7199
= 316 142
imp 7201 89
all 7202
imp 7203 89
* 315 17
+ 7205 1
= 7206 1101
imp 7207 89
all 7208
imp 7209 89
imp 123 7210
imp 7204 7211
all 7212
* 317 17
+ 7214 1
= 7215 163
imp 7216 89
all 7217
imp 7218 89
imp 123 7219
imp 2504 7220
all 7221
all 7222
spec 172 208 2795
spec 7223 5 7224
spec 7213 208 7225
spec 7200 5 7226
mp 414 7227 2795
mp 414 7228 2795
mp 7174 7194 7229
mp 2536 7230 2795
mp 7149 7170 7231
mp 7143 7144 7232
intro 7233
mp 2404 7139 7234
intro 7235
intro 7236
gen 7237
gen 7238
gen 7239
mp 2552 7137 7240
intro 7241
imp 2547 512
imp 3705 7243
spec 2526 5 2795
spec 7244 1 7245
mp 2495 7246 2795
mp 2461 7247 2795
intro 7248
gen 7249
intro 7250
gen 7251
mp 2530 7242 7252
intro 7253
imp 606 512
spec 846 5 2795
spec 7255 1 7256
= 184 17
imp 7258 89
all 7259
imp 7260 89
spec 196 5 2795
= 2532 17
imp 7263 89
all 7264
imp 7265 89
= 184 2531
imp 7267 89
all 7268
imp 7269 89
= 316 6864
imp 7271 89
all 7272
imp 7273 89
imp 6910 2935
imp 7274 7275
spec 6771 637 6772
spec 7276 5 7277
spec 2522 5 2795
mp 2495 7279 2795
mp 7270 7278 7280
= 2532 637
imp 7282 89
all 7283
imp 7284 89
= 6865 2531
imp 7286 89
all 7287
imp 7288 89
imp 6623 6910
imp 7289 7290
spec 6925 6639 6926
spec 7291 5 7292
= 6865 69
imp 7294 89
all 7295
imp 7296 89
imp 136 7297
imp 132 7298
spec 6962 1 6963
spec 170 5 7300
spec 7299 1 7301
mp 123 7302 2795
mp 123 7303 2795
mp 7285 7293 7304
mp 2454 2795 2795
intro 7306
intro 7307
mp 2460 2795 7308
intro 7309
dne 7310
mp 2454 7305 7311
mp 7266 7281 7312
mp 7261 7262 7313
intro 7314
mp 215 7257 7315
intro 7316
intro 7317
gen 7318
gen 7319
mp 2527 7254 7320
intro 7321
+ 257 1
= 7323 637
imp 7324 89
all 7325
imp 7326 89
= 7 257
imp 7328 89
all 7329
imp 7330 89
= 184 3681
imp 7332 89
all 7333
imp 7334 89
= 3682 5
imp 7336 89
all 7337
imp 7338 89
imp 7339 201
imp 7335 7340
s 55
spec 2938 7342 2939
spec 7341 6639 7343
= 208 7342
= 6 1
imp 7346 201
spec 125 208 2795
spec 7347 7342 7348
= 1 257
= 257 1
spec 15 1 2795
spec 14 51 7352
+ 5 51
= 1 7354
= 7354 1
s 6360
+ 5 0
s 7358
= 7359 208
add0 1
law 7361
refl 7357
law 7363
subst 7360 6360 1 7362 7364
addS 1 0
law 7366
subst 7356 7357 208 7365 7367
refl 6472
law 7369
subst 7355 6472 208 7368 7370
= 257 208
refl 7342
law 7373
subst 7372 55 1 3043 7374
subst 7351 208 6472 7371 7375
subst 7351 6472 249 7353 7376
subst 7350 7342 249 7377 7374
subst 7346 6472 249 7353 7371
subst 7346 249 7342 7378 7379
mp 7345 7349 7380
mp 7331 7344 7381
= 3682 2531
imp 7383 89
all 7384
imp 7385 89
imp 6623 7339
imp 7386 7387
* 51 127
s 7389
+ 7390 1
= 7391 17
imp 7392 89
all 7393
imp 7394 89
= 7391 5
imp 7396 89
all 7397
imp 7398 89
imp 123 7399
imp 7395 7400
all 7401
spec 140 7342 2795
spec 7402 6639 7403
spec 7388 6639 7404
= 3682 69
imp 7406 89
all 7407
imp 7408 89
imp 123 7409
imp 566 7410
imp 2495 7411
spec 3714 1 3715
spec 3713 1 7413
spec 7412 1 7414
mp 2376 7415 2795
spec 5155 1 5160
mp 5153 7417 5162
mp 2376 7418 2795
mp 253 7416 7419
mp 107 7420 3733
mp 7327 7405 7421
= 6639 6639
= 637 1
imp 7424 6623
spec 125 6639 2795
spec 7425 6639 7426
refl 6639
law 7428
mp 7423 7427 7429
mp 2446 7422 7430
mp 7327 7382 7431
intro 7432
gen 7433
mp 2523 7322 7434
intro 7435
= 2506 7214
imp 7437 89
all 7438
imp 7439 89
* 849 127
= 1296 7441
imp 7442 89
all 7443
imp 7444 89
+ 7441 1
= 7446 5
imp 7447 89
all 7448
imp 7449 89
= 1296 5
imp 7451 89
all 7452
imp 7453 89
imp 7450 7454
imp 7445 7455
+ 2301 1
= 7457 17
imp 7458 89
all 7459
imp 7460 89
= 7457 5
imp 7462 89
all 7463
imp 7464 89
imp 123 7465
imp 7461 7466
all 7467
s 163
spec 140 7469 2795
spec 7468 4287 7470
spec 7456 70 7471
+ 161 51
+ 7473 1
= 7474 7214
imp 7475 89
all 7476
imp 7477 89
= 2506 7473
imp 7479 89
all 7480
imp 7481 89
+ 1294 51
= 1296 7483
imp 7484 89
all 7485
imp 7486 89
+ 7483 1
= 7488 5
imp 7489 89
all 7490
imp 7491 89
imp 7492 7454
imp 7487 7493
+ 163 51
spec 7468 7495 7470
spec 7494 4287 7496
= 7469 7495
= 2505 1
imp 7499 7454
spec 125 7469 2795
spec 7500 7495 7501
+ 51 5230
= 1 7473
= 7473 1
+ 5230 51
+ 1397 1
+ 1 1397
= 7507 7508
spec 15 5230 2795
spec 7509 51 7510
= 7473 6472
refl 7495
law 7513
subst 7512 163 5230 5243 7514
subst 7505 7506 7503 7511 7515
subst 7504 7495 7503 7516 7514
s 5230
+ 1397 51
= 1 7519
= 7519 1
+ 5230 0
s 7522
+ 1397 0
s 7524
= 7525 208
add0 5230
law 7527
refl 7523
law 7529
subst 7526 7522 5230 7528 7530
addS 5230 0
law 7532
subst 7521 7523 7518 7531 7533
refl 7506
law 7535
subst 7520 7506 7518 7534 7536
= 2505 208
refl 7469
law 7539
subst 7538 163 5230 5243 7540
subst 7499 7518 7506 7537 7541
subst 7499 7506 7503 7511 7542
subst 7499 7503 7495 7517 7543
mp 7498 7502 7544
mp 7482 7497 7545
+ 161 17
+ 7547 1
= 7548 7214
imp 7549 89
all 7550
imp 7551 89
= 7474 7547
imp 7553 89
all 7554
imp 7555 89
+ 1294 127
= 7488 7557
imp 7558 89
all 7559
imp 7560 89
+ 7557 1
= 7562 5
imp 7563 89
all 7564
imp 7565 89
imp 7566 7492
imp 7561 7567
+ 2300 51
+ 7569 1
= 7570 17
imp 7571 89
all 7572
imp 7573 89
= 7570 5
imp 7575 89
all 7576
imp 7577 89
imp 123 7578
imp 7574 7579
all 7580
+ 163 5
spec 140 7495 2795
spec 7581 7582 7583
spec 7568 4287 7584
= 162 161
imp 7586 89
all 7587
imp 7588 89
+ 1294 1
= 7590 1294
imp 7591 89
all 7592
imp 7593 89
+ 1294 5
= 7488 7595
imp 7596 89
all 7597
imp 7598 89
imp 253 7599
imp 7594 7600
+ 2300 1
= 7602 2300
imp 7603 89
all 7604
imp 7605 89
+ 2300 17
+ 7607 1
+ 2300 5
= 7608 7609
imp 7610 89
all 7611
imp 7612 89
imp 123 7613
imp 7606 7614
all 7615
* 291 345
+ 7617 1
= 7618 127
imp 7619 89
all 7620
imp 7621 89
+ 7617 17
+ 7623 1
= 7624 150
imp 7625 89
all 7626
imp 7627 89
imp 123 7628
imp 7622 7629
all 7630
all 7631
spec 159 163 2795
spec 7632 163 7633
spec 7616 51 7634
spec 7601 5 7635
spec 107 163 2795
mp 7589 7636 7637
mp 566 7638 2795
mp 7556 7585 7639
= 7582 4287
= 7547 1
imp 7642 7566
spec 125 7582 2795
spec 7643 4287 7644
+ 5 5230
= 1 7214
= 7214 1
+ 51 127
* 7649 5
+ 51 142
* 7651 17
= 7652 1
+ 256 163
+ 3680 161
= 7655 1
+ 5 163
+ 17 161
= 7658 25
refl 7657
law 7660
subst 7659 163 5230 5243 7661
+ 1 161
= 7655 7663
spec 56 5 2795
refl 7654
law 7666
subst 7664 256 5 7665 7667
subst 7656 7657 7646 7662 7668
* 7651 1
+ 55 1103
= 7670 7671
spec 6438 127 6439
spec 7672 5 7673
subst 7653 7654 7646 7669 7674
= 7214 3519
= 317 1
+ 127 51
+ 1 142
= 143 7679
spec 15 127 2795
spec 7680 51 7681
+ 142 51
= 1 7683
= 7683 1
+ 127 0
s 7686
+ 142 0
s 7688
= 7689 208
add0 127
law 7691
refl 7687
law 7693
subst 7690 7686 127 7692 7694
addS 127 0
law 7696
subst 7685 7687 315 7695 7697
refl 7678
law 7699
subst 7684 7678 315 7698 7700
subst 7677 7678 7649 7682 7701
refl 4287
law 7703
subst 7676 315 7649 7702 7704
subst 7648 7650 7646 7675 7705
subst 7647 4287 7646 7706 7704
+ 5230 5
spec 7509 5 7510
= 7547 42
refl 7582
law 7711
subst 7710 163 5230 5243 7712
subst 7642 7708 7646 7709 7713
subst 7642 7646 4287 7707 7714
mp 7641 7645 7715
mp 7552 7640 7716
mp 7478 7546 7717
mp 7440 7472 7718
= 2722 142
imp 7720 89
all 7721
imp 7722 89
= 7446 1101
imp 7724 89
all 7725
imp 7726 89
imp 136 7727
imp 7723 7728
= 4017 345
imp 7730 89
all 7731
imp 7732 89
= 6675 346
imp 7734 89
all 7735
imp 7736 89
imp 123 7737
imp 7733 7738
all 7739
= 4318 127
imp 7741 89
all 7742
imp 7743 89
* 3260 17
+ 7745 1
= 7746 163
imp 7747 89
all 7748
imp 7749 89
imp 123 7750
imp 7744 7751
all 7752
all 7753
spec 172 315 2795
spec 7754 17 7755
spec 7740 5 7756
spec 7729 1 7757
mp 2504 7758 2795
mp 123 7759 2795
mp 7219 7719 7760
intro 7761
intro 7762
intro 7763
gen 7764
gen 7765
gen 7766
gen 7767
mp 2517 7436 7768
intro 7769
= 17 51
imp 7771 89
imp 1553 2385
imp 7772 7773
imp 1705 7774
spec 2490 5 2795
spec 7775 1 7776
mp 1506 7777 2795
mp 2495 6113 2795
mp 6112 7779 6121
intro 7780
mp 2486 7778 7781
spec 6845 1 6846
mp 201 7783 2795
mp 202 7782 7784
intro 7785
intro 7786
intro 7787
gen 7788
gen 7789
mp 2500 7770 7790
intro 7791
mp 2486 6111 2795
mp 119 2795 7793
intro 7794
intro 7795
intro 7796
intro 7797
gen 7798
gen 7799
mp 2491 7792 7800
intro 7801
= 2442 183
imp 7803 89
all 7804
imp 7805 89
+ 295 1
= 7807 2436
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 2483 7817
all 7818
= 2442 0
imp 7820 89
all 7821
imp 7822 89
= 249 2436
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7823 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
ind 2483
spec 7831 0 2795
mp 2429 7835 2795
intro 7836
mp 7833 7834 7837
= 2442 317
imp 7839 89
all 7840
imp 7841 89
+ 1033 1
= 7843 2436
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 2547 7853
spec 2479 5 2795
spec 7854 1 7855
mp 2461 7856 2795
mp 2477 2795 7857
intro 7858
gen 7859
mp 2482 2795 7860
intro 7861
dne 7862
intro 7863
gen 7864
mp 7819 7838 7865
mp 2484 7802 7866
intro 7867
= 7145 183
imp 7869 89
all 7870
imp 7871 89
s 6
* 7873 7873
= 7807 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
spec 2475 208 2795
* 295 295
= 7 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7158 7888
imp 7889 89
= 8 6607
imp 7891 89
all 7892
imp 7893 89
= 2436 1
imp 7894 7895
imp 7158 7896
spec 229 7161 2795
spec 7897 6 7898
= 2467 5
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
= 8 315
imp 7905 89
all 7906
imp 7907 89
imp 7904 7908
spec 2432 6 2795
spec 7909 7161 7910
mp 7812 7911 2795
mp 7872 7899 7912
mp 2458 2795 2795
intro 7914
intro 7915
mp 2460 2795 7916
intro 7917
dne 7918
mp 2458 7913 7919
spec 2449 208 2795
subst 7890 7161 6 7920 7921
mp 7881 7882 7922
intro 7923
mp 2477 2795 7924
intro 7925
spec 2475 1 2795
= 25 183
imp 7928 89
all 7929
imp 7930 89
imp 136 6623
imp 2536 7932
= 6865 17
imp 7934 89
all 7935
imp 7936 89
imp 123 6910
imp 7937 7938
all 7939
spec 140 6639 2795
spec 7940 5 7941
spec 7933 6 7942
mp 2454 7943 7311
spec 117 5 2795
mp 7931 7944 7945
mp 7806 2795 7946
mp 7811 7947 2795
intro 7948
mp 7814 7927 7949
intro 7950
mp 2477 2795 7951
intro 7952
mp 7812 7926 7953
intro 7954
dne 7955
intro 7956
gen 7957
gen 7958
mp 2480 7868 7959
intro 7960
spec 107 6639 2795
mp 2446 2795 7962
spec 2440 1 2795
mp 2440 7963 7964
intro 7965
gen 7966
mp 2450 7961 7967
intro 7968
s 6639
+ 1 1
+ 7970 7971
= 7972 7161
spec 2438 7971 2795
+ 5 5
+ 2434 7975
= 7976 1
+ 1 6639
+ 1 7978
+ 51 7979
= 1 2436
* 249 249
* 6384 6384
= 7983 1
+ 249 7978
spec 6388 1 6389
spec 6387 7978 7986
* 1 249
+ 6412 7988
* 51 6384
* 5 6384
+ 7990 7991
= 7992 1
+ 249 7988
+ 6384 7991
= 7995 6385
= 7991 1
+ 52 6639
* 5 51
+ 7999 637
+ 1 637
= 8000 8001
spec 53 1 2795
refl 7998
law 8004
subst 8002 52 1 8003 8005
* 5 249
+ 7999 59
= 8007 8008
spec 74 1 2795
spec 73 51 8010
spec 8009 1 8011
subst 7997 7998 7978 8006 8012
refl 7994
law 8014
subst 7996 7988 7978 8013 8015
+ 1 7991
= 7992 8017
= 7990 1
+ 2422 256
= 8020 1
+ 51 55
+ 51 256
= 8023 249
refl 8022
law 8025
subst 8024 55 1 3043 8026
+ 1 256
= 8020 8028
refl 6413
law 8030
subst 8029 2422 51 6402 8031
subst 8021 8022 249 8027 8032
spec 6414 1 6420
subst 8019 6413 249 8033 8034
refl 7989
law 8036
subst 8018 6412 249 8035 8037
subst 7993 7994 7985 8016 8038
spec 6438 1 6439
spec 6437 249 8040
subst 7984 7989 7985 8039 8041
subst 7984 7985 7980 7987 8042
* 249 208
* 6384 6
= 8045 6435
refl 8044
law 8047
subst 8046 208 249 7379 8048
* 1 6
= 2436 8050
refl 7161
law 8052
subst 8051 208 249 7379 8053
subst 7895 8044 7982 8049 8054
subst 7895 7982 7980 8043 8055
subst 7981 7161 7980 8056 8053
+ 51 6639
+ 8058 7971
+ 51 637
+ 8060 7975
= 8061 1
+ 6639 7971
+ 51 8063
+ 637 7975
+ 51 8065
= 8066 249
= 8065 1
+ 6639 1
+ 1 8069
+ 637 5
+ 5 8071
= 8072 8
= 2442 8001
spec 15 6639 2795
spec 8074 1 8075
refl 8070
law 8077
subst 8073 8069 7978 8076 8078
+ 637 8
+ 5 2442
= 8080 8081
+ 2531 8
+ 5 2532
= 8083 8084
all 8085
spec 34 6639 2795
spec 8086 1 8087
spec 8082 1 8088
subst 8068 8070 7979 8079 8089
refl 8064
law 8091
subst 8067 8063 7979 8090 8092
+ 8060 1
+ 51 2442
= 8094 8095
spec 6388 6639 6389
spec 8096 7971 8097
subst 8062 8064 7980 8093 8098
+ 1 7975
= 7976 8100
= 2434 1
+ 6639 51
spec 8074 51 8075
+ 637 51
= 1 8105
= 8105 1
+ 6639 0
s 8108
+ 637 0
s 8110
= 8111 208
add0 6639
law 8113
refl 8109
law 8115
subst 8112 8108 6639 8114 8116
addS 6639 0
law 8118
subst 8107 8109 7970 8117 8119
refl 8103
law 8121
subst 8106 8103 7970 8120 8122
subst 8102 8103 8058 8104 8123
refl 7972
law 8125
subst 8101 7970 8058 8124 8126
subst 7977 8059 7980 8099 8127
subst 7977 7980 7161 8057 8128
mp 7973 7974 8129
intro 8130
gen 8131
mp 2441 7969 8132
intro 8133
imp 219 89
spec 846 1 2795
spec 845 5 8136
mp 8135 8137 2795
mp 201 2795 8138
intro 8139
dne 8140
intro 8141
gen 8142
gen 8143
mp 2433 8134 8144
intro 8145
+ 2416 0
= 8147 0
spec 2419 0 2795
= 8147 1
+ 0 0
add0 0
law 8152
= 8147 6360
mul0 0
law 8155
refl 8147
law 8157
subst 8154 2416 0 8156 8158
subst 8150 8151 0 8153 8159
mp 8148 8149 8160
intro 8161
mp 2421 2795 8162
= 6340 2422
spec 2424 0 2795
= 6340 1
= 1 2422
refl 2422
law 8168
subst 8167 2422 51 6402 8169
subst 8166 51 2422 8170 6344
mp 8164 8165 8171
intro 8172
mp 2426 8163 8173
intro 8174
mp 2429 8146 8175
intro 8176
spec 2397 1 2795
mp 2376 8178 2795
mp 2385 8179 2795
imp 512 89
imp 2376 8181
imp 8182 89
imp 8183 89
imp 709 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
spec 8187 1 2795
spec 2401 5 6818
mp 602 8191 2795
spec 5155 5 5160
mp 5153 8193 5162
mp 2495 8194 2795
mp 566 3749 8195
mp 3746 8196 3753
intro 8197
mp 2399 8192 8198
mp 206 8199 3772
intro 8200
mp 3740 3745 8201
mp 253 6158 8202
mp 6082 8203 6167
mp 2376 2795 8204
spec 225 1 2795
spec 224 5 8206
spec 2359 1 2795
spec 2358 5 8208
mp 602 8209 2795
mp 2399 8210 8198
mp 219 8207 8211
mp 2386 8212 2795
mp 414 8205 8213
intro 8214
mp 2406 6197 8215
intro 8216
mp 2409 8190 8217
intro 8218
intro 8219
mp 2386 2795 2795
intro 8221
intro 8222
mp 2388 2795 8223
intro 8224
dne 8225
mp 2386 8220 8226
intro 8227
mp 2377 2795 2795
intro 8229
intro 8230
mp 2388 2795 8231
intro 8232
dne 8233
mp 2377 8228 8234
intro 8235
mp 2389 2795 2795
intro 8237
intro 8238
mp 2391 2795 8239
intro 8240
dne 8241
mp 2389 8236 8242
intro 8243
mp 2391 2795 6199
intro 8245
dne 8246
mp 602 8244 8247
intro 8248
mp 2392 8249 2795
mp 8189 2795 8250
intro 8251
gen 8252
mp 2394 8180 8253
intro 8254
dne 8255
intro 8256
intro 8257
gen 8258
mp 2415 8177 8259
intro 8260
spec 2365 1 2795
subst 602 5 0 2795 2795
mp 2364 8262 8263
mp 206 2795 8264
intro 8265
intro 8266
intro 8267
gen 8268
gen 8269
mp 2403 8261 8270
intro 8271
imp 2751 89
imp 2377 8273
imp 8274 89
imp 8275 89
imp 709 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
spec 8279 1 2795
mp 2386 8229 2795
intro 8283
mp 2389 6197 8284
intro 8285
mp 2392 8282 8286
intro 8287
mp 8281 2795 8288
intro 8289
dne 8290
intro 8291
intro 8292
gen 8293
mp 2381 6086 8294
intro 8295
mp 2384 2795 8296
intro 8297
dne 8298
intro 8299
intro 8300
gen 8301
mp 2398 8272 8302
intro 8303
spec 2369 1 2795
spec 2368 51 8305
mp 1992 8306 2795
spec 97 1 2795
mp 97 8307 8308
intro 8309
gen 8310
mp 2372 8304 8311
intro 8312
imp 598 1552
imp 136 8314
spec 229 5 2795
spec 8315 1 8316
imp 207 136
imp 1705 8318
spec 2359 5 2795
spec 8319 1 8320
mp 1506 8321 2795
mp 207 8322 2795
mp 123 8317 8323
mp 2399 8210 2795
mp 219 8324 8325
mp 119 2795 8326
intro 8327
subst 119 0 5 3753 2795
intro 8329
= 48 17
imp 8331 89
all 8332
imp 8333 89
spec 2365 5 2795
subst 709 1 0 2795 2795
mp 8334 8335 8336
mp 1565 8330 8337
subst 2378 1 5 8338 3758
mp 119 2795 8339
intro 8340
mp 207 8328 8341
intro 8342
dne 8343
mp 119 2795 8344
intro 8345
subst 1552 0 1 3759 2795
intro 8347
mp 206 8348 8264
mp 119 2795 8349
intro 8350
mp 2399 8346 8351
intro 8352
dne 8353
intro 8354
intro 8355
gen 8356
gen 8357
mp 2370 8313 8358
intro 8359
spec 49 1 2795
= 1 1912
refl 48
law 8363
subst 8362 48 5 2795 8364
subst 1552 48 0 8361 8365
mp 1565 2795 8366
intro 8367
gen 8368
mp 2363 2795 8369
intro 8370
dne 8371
intro 8372
gen 8373
mp 2366 8360 8374
intro 8375
all 1608
imp 8377 89
= 128 163
imp 8379 89
all 8380
imp 8381 89
= 143 161
imp 8383 89
all 8384
imp 8385 89
= 162 5
imp 8387 89
all 8388
imp 8389 89
imp 8390 920
imp 8386 8391
= 4146 17
imp 8393 89
all 8394
imp 8395 89
= 4146 5
imp 8397 89
all 8398
imp 8399 89
imp 123 8400
imp 8396 8401
all 8402
spec 140 17 2795
spec 8403 70 8404
spec 8392 5 8405
= 143 1101
imp 8407 89
all 8408
imp 8409 89
imp 253 8410
spec 593 17 2795
spec 8411 1 8412
mp 253 8413 6161
mp 8382 8406 8414
= 163 1
imp 8416 8390
spec 125 70 2795
spec 8417 5 8418
mp 1503 8419 2795
mp 8378 8415 8420
intro 8421
* 17 0
mul0 17
law 8424
= 163 575
refl 70
law 8427
subst 8426 1 0 2795 8428
subst 8416 8423 0 8425 8429
= 1 163
subst 8431 70 5 2795 8428
subst 1552 70 0 8430 8432
mp 1565 2795 8433
intro 8434
mp 207 8422 8435
mp 132 2795 8436
intro 8437
gen 8438
mp 1505 2795 8439
intro 8440
dne 8441
intro 8442
intro 8443
gen 8444
gen 8445
mp 2360 8376 8446
intro 8447
* 415 291
= 184 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 2184
all 8454
all 8455
s 7617
* 8457 5
s 8458
= 316 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 127
= 17 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8472 89
imp 8456 8473
imp 8474 89
imp 8475 89
imp 270 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 2210
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
spec 8487 1 2795
imp 1243 8484
* 2168 271
= 184 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 2875
all 8497
all 8498
* 363 142
s 8500
* 8501 5
s 8502
= 316 8503
imp 8504 89
all 8505
imp 8506 89
* 1 8503
+ 8508 127
= 17 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8507 8514
imp 8515 89
imp 8516 89
imp 8499 8517
imp 8518 89
imp 8519 89
imp 270 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 445 8528
all 8529
= 2722 2658
imp 8531 89
all 8532
imp 8533 89
+ 2663 345
= 17 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 89
imp 2656 8543
imp 8544 89
imp 8545 89
imp 270 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 4154 2184
all 8555
all 8556
= 316 4159
imp 8558 89
all 8559
imp 8560 89
+ 4164 127
= 17 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8561 8567
imp 8568 89
imp 8569 89
imp 8557 8570
imp 8571 89
imp 8572 89
imp 270 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
* 2859 271
= 184 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 3091
all 8587
all 8588
s 5210
* 8590 5
s 8591
= 316 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 127
= 17 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
imp 8605 89
imp 8589 8606
imp 8607 89
imp 8608 89
imp 270 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 344 8617
all 8618
all 8619
imp 8581 8620
imp 2296 3162
all 8622
all 8623
imp 8624 2317
imp 8625 89
imp 8626 89
imp 270 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 344 8635
all 8636
all 8637
imp 3837 8638
all 8639
spec 2334 142 2795
spec 8640 127 8641
spec 8621 17 8642
mp 8554 8643 2795
spec 8530 5 8644
spec 8491 1 8645
mp 344 8646 2795
mp 2328 2795 8647
mp 456 8648 2795
intro 8649
mp 2342 8490 8650
intro 8651
intro 8652
mp 456 2795 2795
intro 8654
intro 8655
mp 2336 2795 8656
intro 8657
dne 8658
mp 456 8653 8659
intro 8660
mp 344 2795 2795
intro 8662
intro 8663
mp 2336 2795 8664
intro 8665
dne 8666
mp 344 8661 8667
intro 8668
mp 2337 8669 2795
mp 8489 2795 8670
intro 8671
gen 8672
mp 2339 2795 8673
intro 8674
dne 8675
intro 8676
mp 2346 2795 8677
imp 1243 2210
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 1243 89
all 8684
imp 445 89
all 8686
imp 8687 89
spec 1068 17 2795
spec 8688 5 8689
* 415 5
+ 17 8691
+ 51 3178
= 8692 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 5853 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
spec 8704 1 2795
= 848 8459
imp 8708 89
all 8709
imp 8710 89
+ 8464 142
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 8456 8720
imp 8721 89
imp 8722 89
imp 270 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
* 2168 363
= 184 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 2875
all 8737
all 8738
s 2292
* 8740 5
s 8741
= 2722 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 345
= 17 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
imp 8755 89
imp 8739 8756
imp 8757 89
imp 8758 89
imp 270 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
= 316 8742
imp 8768 89
all 8769
imp 8770 89
+ 8747 127
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 89
imp 8739 8780
imp 8781 89
imp 8782 89
imp 270 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 1552
imp 8767 8792
* 2859 415
= 184 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 3091
all 8799
all 8800
s 8449
* 8802 5
s 8803
= 848 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 142
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
imp 8817 89
imp 8801 8818
imp 8819 89
imp 8820 89
imp 270 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
= 316 8804
imp 8830 89
all 8831
imp 8832 89
+ 8809 127
= 17 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8833 8839
imp 8840 89
imp 8841 89
imp 8801 8842
imp 8843 89
imp 8844 89
imp 270 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 119
imp 8829 8854
all 8855
imp 5066 119
imp 3176 8857
all 8858
all 8859
spec 1284 345 2795
spec 8860 161 8861
spec 8856 5 8862
spec 8793 1 8863
mp 8731 8864 2795
imp 5853 8791
imp 2198 8617
all 8867
= 4017 4159
imp 8869 89
all 8870
imp 8871 89
+ 4164 271
= 17 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
imp 8880 89
imp 8557 8881
imp 8882 89
imp 8883 89
imp 270 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
* 3075 271
= 184 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 3162
all 8898
all 8899
* 2168 142
s 8901
* 8902 5
s 8903
= 316 8904
imp 8905 89
all 8906
imp 8907 89
* 1 8904
+ 8909 127
= 17 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8908 8915
imp 8916 89
imp 8917 89
imp 8900 8918
imp 8919 89
imp 8920 89
imp 270 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 344 8929
all 8930
all 8931
imp 5003 8932
imp 2296 3215
all 8934
all 8935
imp 8936 2317
imp 8937 89
imp 8938 89
imp 270 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 344 8947
all 8948
all 8949
imp 3889 8950
all 8951
spec 2334 345 2795
spec 8952 142 8953
spec 8933 127 8954
mp 8892 8955 2795
spec 8868 17 8956
spec 8866 1 8957
mp 1243 8958 2795
mp 8484 8865 8959
subst 8700 5 1 8960 2795
mp 2209 5986 8961
intro 8962
mp 8680 8707 8963
intro 8964
mp 8706 2795 8965
intro 8966
gen 8967
mp 8685 8690 8968
intro 8969
dne 8970
intro 8971
mp 2341 2795 8656
intro 8973
dne 8974
mp 456 8972 8975
intro 8976
mp 2328 2795 2795
intro 8978
intro 8979
mp 2341 2795 8980
intro 8981
dne 8982
mp 2328 8977 8983
intro 8984
mp 2342 8985 2795
mp 8683 2795 8986
intro 8987
gen 8988
mp 2344 2795 8989
intro 8990
dne 8991
intro 8992
mp 2347 8678 8993
intro 8994
intro 8995
gen 8996
gen 8997
gen 8998
gen 8999
gen 9000
mp 2356 8448 9001
intro 9002
* 363 1022
= 184 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 431
all 9009
all 9010
* 271 317
s 9012
* 9013 5
s 9014
= 316 9015
imp 9016 89
all 9017
imp 9018 89
* 1 9015
+ 9020 127
= 17 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9019 9026
imp 9027 89
imp 9028 89
imp 9011 9029
imp 9030 89
imp 9031 89
imp 270 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 1209 9040
all 9041
imp 2330 9042
all 9043
* 291 0
= 184 9045
imp 9046 89
all 9047
imp 9048 89
imp 9049 379
all 9050
all 9051
* 345 0
s 9053
* 9054 5
s 9055
= 316 9056
imp 9057 89
all 9058
imp 9059 89
* 1 9056
+ 9061 127
= 17 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9060 9067
imp 9068 89
imp 9069 89
imp 9052 9070
imp 9071 89
imp 9072 89
imp 270 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 1181 9081
all 9082
ind 2330
* 363 0
= 184 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 431
all 9090
all 9091
* 271 0
s 9093
* 9094 5
s 9095
= 316 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 127
= 17 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 89
imp 9092 9110
imp 9111 89
imp 9112 89
imp 270 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
subst 2378 1 51 5834 3758
imp 800 431
all 9123
all 9124
= 255 4288
imp 9126 89
all 9127
imp 9128 89
+ 4293 51
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9129 9135
imp 9136 89
imp 9137 89
imp 9125 9138
imp 9139 89
imp 9140 89
imp 270 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
* 127 0
= 1 9150
refl 8423
law 9152
subst 9151 8423 0 8425 9153
spec 561 127 2795
subst 9149 0 8423 9154 9155
subst 9121 51 1 9122 9156
intro 9157
gen 9158
mp 9083 9084 9159
* 415 3260
= 184 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 2184
all 9166
all 9167
* 291 849
s 9169
* 9170 5
s 9171
= 848 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 142
= 17 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
imp 9185 89
imp 9168 9186
imp 9187 89
imp 9188 89
imp 270 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
* 2168 2714
= 184 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 2875
all 9203
all 9204
s 9004
* 9206 5
s 9207
= 316 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 127
= 17 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
imp 9221 89
imp 9205 9222
imp 9223 89
imp 9224 89
imp 270 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
subst 1657 5 1244 2795 3752
* 142 291
s 9235
+ 9236 1
= 9237 4288
imp 9238 89
all 9239
imp 9240 89
+ 4293 9235
= 17 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9241 9247
imp 9248 89
imp 9249 89
imp 4317 9250
imp 9251 89
imp 9252 89
imp 270 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
+ 161 142
* 142 183
+ 1294 345
= 9264 1
+ 1397 142
* 345 315
= 1 9267
= 9267 1
+ 51 17
* 142 9270
* 345 7649
= 9272 1
+ 142 1397
+ 1 345
= 4146 9275
spec 15 142 2795
spec 9276 1397 9277
* 142 51
+ 9279 161
* 345 51
+ 9281 1294
= 9282 1
+ 142 161
+ 345 1294
= 9285 4146
= 348 5887
spec 66 142 2795
spec 9287 17 9288
refl 9284
law 9290
subst 9286 161 1397 9289 9291
+ 1 1294
= 9282 9293
spec 53 142 2795
refl 9280
law 9296
subst 9294 9279 142 9295 9297
subst 9283 9284 9274 9292 9298
* 345 249
+ 9281 348
= 9300 9301
* 271 8
+ 394 396
= 9303 9304
all 9305
spec 74 142 2795
spec 9306 51 9307
spec 9302 17 9308
subst 9273 9280 9274 9299 9309
subst 9273 9274 9266 9278 9310
= 9267 348
= 315 1
+ 17 51
+ 1 127
= 128 9315
spec 15 17 2795
spec 9316 51 9317
= 1 7678
= 7678 1
+ 17 0
s 9321
= 7687 208
add0 17
law 9324
refl 9322
law 9326
subst 9323 9321 17 9325 9327
addS 17 0
law 9329
subst 9320 9322 183 9328 9330
refl 9314
law 9332
subst 9319 9314 183 9331 9333
subst 9313 9314 9270 9318 9334
refl 9263
law 9336
subst 9312 183 9270 9335 9337
subst 9269 9271 9266 9311 9338
subst 9268 9263 9266 9339 9337
= 9264 9275
refl 9262
law 9342
subst 9341 161 1397 9289 9343
subst 9265 9266 9263 9340 9344
+ 8732 2168
= 184 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 2875
all 9351
all 9352
+ 2292 363
s 9354
* 9355 5
s 9356
= 2080 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 1536
= 17 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
imp 9370 89
imp 9353 9371
imp 9372 89
imp 9373 89
imp 270 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 5003 9382
+ 8794 271
= 184 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 3091
all 9389
all 9390
+ 8449 142
s 9392
* 9393 5
s 9394
= 1296 9395
imp 9396 89
all 9397
imp 9398 89
* 1 9395
+ 9400 1294
= 17 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9399 9406
imp 9407 89
imp 9408 89
imp 9391 9409
imp 9410 89
imp 9411 89
imp 270 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 3889 9420
all 9421
* 3075 2168
+ 9423 271
= 184 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 3162
all 9429
all 9430
+ 8732 142
s 9432
* 9433 5
s 9434
= 1296 9435
imp 9436 89
all 9437
imp 9438 89
* 1 9435
+ 9440 1294
= 17 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9439 9446
imp 9447 89
imp 9448 89
imp 9431 9449
imp 9450 89
imp 9451 89
imp 270 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 3454 9460
all 9461
all 9462
imp 8791 9463
imp 1290 3215
all 9465
all 9466
imp 9467 1314
imp 9468 89
imp 9469 89
imp 270 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 3975 9478
all 9479
all 9480
imp 3889 9481
all 9482
spec 1331 345 2795
spec 9483 161 9484
spec 9464 1 9485
spec 8866 1 2795
mp 1243 9487 2795
mp 8484 9486 9488
spec 9422 142 9489
spec 9383 127 9490
mp 8892 9491 2795
subst 9261 9262 9263 9345 9492
subst 9233 1244 5 9234 9493
intro 9494
mp 1245 9495 5983
intro 9496
mp 1243 9497 5991
intro 9498
mp 1248 9499 2795
mp 9197 2795 9500
intro 9501
gen 9502
mp 1250 5900 9503
intro 9504
dne 9505
intro 9506
gen 9507
intro 9508
gen 9509
mp 9044 9160 9510
intro 9511
gen 9512
gen 9513
gen 9514
mp 2335 9003 9515
intro 9516
= 249 163
imp 9518 89
all 9519
imp 9520 89
imp 253 9521
imp 782 9522
spec 573 5 2795
spec 9523 1 9524
mp 566 2795 2795
intro 9526
intro 9527
mp 2223 2795 9528
intro 9529
dne 9530
mp 566 9525 9531
mp 253 2795 2795
intro 9533
intro 9534
mp 2237 2795 9535
intro 9536
dne 9537
mp 253 9532 9538
mp 570 2795 9539
* 1536 1
= 9541 5
imp 9542 89
all 9543
imp 9544 89
imp 1705 9545
imp 1959 9546
= 70 646
imp 9548 89
all 9549
imp 9550 89
all 9547
imp 9552 89
imp 9551 9553
= 575 646
imp 9555 89
all 9556
imp 9557 89
imp 9554 89
imp 9559 89
imp 9558 9560
imp 786 2029
all 9562
imp 665 1982
all 9564
all 4744
imp 9566 89
= 59 1101
imp 9568 89
all 9569
imp 9570 89
* 3671 1
= 9572 5
imp 9573 89
all 9574
imp 9575 89
imp 1506 9576
imp 1963 9577
all 9578
imp 9579 89
imp 9571 9580
imp 9581 89
imp 9582 89
imp 9567 9583
imp 9584 89
imp 9565 9585
spec 2027 17 2795
spec 9586 5 9587
mp 9563 9588 2795
mp 9559 2795 2795
intro 9590
intro 9591
mp 9561 9589 9592
intro 9593
dne 9594
mp 9552 2795 2795
intro 9596
intro 9597
mp 9554 9595 9598
intro 9599
dne 9600
spec 9547 1 9601
= 575 3508
imp 9603 89
all 9604
imp 9605 89
imp 9606 1705
imp 1705 9606
imp 9608 89
imp 9607 9609
imp 6015 89
imp 2617 9611
spec 2043 1 2795
spec 2042 5 9613
spec 9612 17 9614
mp 9563 9615 2795
mp 9607 2795 2795
intro 9617
intro 9618
mp 9610 9616 9619
intro 9620
dne 9621
* 271 291
= 184 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 2184
all 9628
all 9629
* 142 345
s 9631
* 9632 5
s 9633
= 316 9634
imp 9635 89
all 9636
imp 9637 89
* 1 9634
+ 9639 127
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9638 9645
imp 9646 89
imp 9647 89
imp 9630 9648
imp 9649 89
imp 9650 89
imp 270 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 2210
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 9606
imp 9606 9664
imp 9666 89
imp 9665 9667
imp 3837 8701
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 1959
imp 1959 9673
imp 9675 89
imp 9674 9676
imp 9677 89
all 9678
imp 9679 89
imp 782 9680
mp 9679 2795 2795
intro 9682
intro 9683
mp 9681 2795 9684
intro 9685
dne 9686
spec 9678 64 9687
mp 9665 2795 2795
intro 9689
intro 9690
mp 9668 9688 9691
intro 9692
dne 9693
imp 9627 431
all 9695
all 9696
imp 9697 9648
imp 9698 89
imp 9699 89
imp 270 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 2210
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9627 2255
all 9714
all 9715
imp 9716 9648
imp 9717 89
imp 9718 89
imp 270 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 2210
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
* 2859 2168
* 5 9733
s 9734
+ 9735 1
= 9736 297
imp 9737 89
all 9738
imp 9739 89
+ 302 9734
= 142 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9740 9746
imp 9747 89
imp 290 9748
imp 275 9749
all 9750
all 9751
imp 9752 333
imp 9753 89
imp 9754 89
imp 270 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 8701
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 2198 8701
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 9673
imp 9768 9774
* 3075 291
* 5 9776
s 9777
+ 9778 1
= 9779 297
imp 9780 89
all 9781
imp 9782 89
+ 302 9777
= 142 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 290 9791
imp 275 9792
all 9793
all 9794
imp 9795 333
imp 9796 89
imp 9797 89
imp 270 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
+ 17 5350
+ 51 3231
= 9807 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9806 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 344 9816
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 3889 9816
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9826 9831
imp 9821 9832
all 9833
* 2859 5
+ 17 9835
* 2859 1
+ 51 9837
= 9836 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 2142 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 344 9846
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 393 9846
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9856 9861
imp 9851 9862
all 9863
all 9864
spec 2157 345 2795
spec 9865 142 9866
spec 9834 127 9867
spec 9775 64 9868
imp 1457 9749
all 9870
all 9871
imp 9872 1478
imp 9873 89
imp 9874 89
imp 270 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 8701
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
* 3075 2859
* 5 9889
s 9890
+ 9891 1
= 9892 297
imp 9893 89
all 9894
imp 9895 89
+ 302 9890
= 142 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9896 9902
imp 9903 89
imp 290 9904
imp 1457 9905
all 9906
all 9907
imp 9908 1478
imp 9909 89
imp 9910 89
imp 270 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 9816
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
all 9924
imp 9768 9925
imp 1489 9846
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
all 9931
imp 9826 9932
all 9933
spec 1498 345 2795
spec 9934 1536 9935
spec 9926 1 9936
mp 2274 9937 2795
spec 9888 5 9938
mp 9732 9869 9939
= 70 3508
imp 9941 89
all 9942
imp 9943 89
imp 9713 9944
imp 9944 9713
imp 9946 89
imp 9945 9947
imp 9773 1705
imp 1705 9773
imp 9950 89
imp 9949 9951
imp 9952 89
all 9953
imp 9954 89
imp 566 9955
mp 9954 2795 2795
intro 9957
intro 9958
mp 9956 2795 9959
intro 9960
dne 9961
spec 9953 64 9962
mp 9946 2795 2795
intro 9964
intro 9965
mp 9948 9963 9966
intro 9967
dne 9968
spec 9942 1 2795
mp 65 9970 3522
intro 9971
mp 9944 9969 9972
mp 9713 9940 9973
mp 9664 9694 9974
mp 9606 9622 9975
mp 1705 9602 9976
= 70 5230
imp 9978 89
all 9979
imp 9980 89
imp 9981 1506
imp 1506 9981
imp 9983 89
imp 9982 9984
imp 709 2615
all 9986
imp 1889 602
imp 602 1889
imp 9989 89
imp 9988 9990
imp 9991 89
imp 6018 9992
spec 2042 17 9613
spec 9993 5 9994
imp 9565 6018
spec 2160 17 2795
spec 9996 5 9997
mp 9563 9998 2795
mp 9987 9995 9999
mp 9982 2795 2795
intro 10001
intro 10002
mp 9985 10000 10003
intro 10004
dne 10005
* 271 363
= 184 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 431
all 10012
all 10013
* 142 271
s 10015
* 10016 5
s 10017
= 316 10018
imp 10019 89
all 10020
imp 10021 89
* 1 10018
+ 10023 127
= 17 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10022 10029
imp 10030 89
imp 10031 89
imp 10014 10032
imp 10033 89
imp 10034 89
imp 270 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 2210
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 9981
imp 9981 10048
imp 10050 89
imp 10049 10051
spec 9953 3519 9962
mp 10049 2795 2795
intro 10054
intro 10055
mp 10052 10053 10056
intro 10057
dne 10058
imp 10011 2184
all 10060
all 10061
imp 10062 10032
imp 10063 89
imp 10064 89
imp 270 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 2210
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
* 415 2168
* 5 10079
s 10080
+ 10081 1
= 10082 297
imp 10083 89
all 10084
imp 10085 89
+ 302 10080
= 142 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 290 10094
imp 10011 10095
all 10096
all 10097
imp 10098 10032
imp 10099 89
imp 10100 89
imp 270 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 2210
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
* 2168 2859
* 5 10115
s 10116
+ 10117 1
= 10118 297
imp 10119 89
all 10120
imp 10121 89
+ 302 10116
= 142 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10122 10128
imp 10129 89
imp 290 10130
imp 275 10131
all 10132
all 10133
imp 10134 333
imp 10135 89
imp 10136 89
imp 270 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 8701
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 9673 9773
imp 10150 10151
* 2859 291
* 5 10153
s 10154
+ 10155 1
= 10156 297
imp 10157 89
all 10158
imp 10159 89
+ 302 10154
= 142 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
imp 290 10168
imp 275 10169
all 10170
all 10171
imp 10172 333
imp 10173 89
imp 10174 89
imp 270 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 9816
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 3837 9816
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 9826 10193
imp 10188 10194
all 10195
spec 9865 127 9866
spec 10196 142 10197
spec 10152 3519 10198
imp 1457 10131
all 10200
all 10201
imp 10202 1478
imp 10203 89
imp 10204 89
imp 270 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 8701
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 275 10095
all 10219
all 10220
imp 10221 333
imp 10222 89
imp 10223 89
imp 270 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 2210
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
* 2859 3075
* 5 10238
s 10239
+ 10240 1
= 10241 297
imp 10242 89
all 10243
imp 10244 89
+ 302 10239
= 142 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 290 10253
imp 1457 10254
all 10255
all 10256
imp 10257 1478
imp 10258 89
imp 10259 89
imp 270 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 9816
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
all 10273
imp 10150 10274
spec 9934 6019 9935
spec 10275 1 10276
imp 1213 1154
all 10278
all 10279
imp 10280 1232
imp 10281 89
imp 10282 89
imp 270 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 8701
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
spec 9287 127 9288
subst 10296 1536 6019 10297 2795
mp 10237 10277 10298
spec 10218 17 10299
mp 10114 10199 10300
= 575 5230
imp 10302 89
all 10303
imp 10304 89
imp 10078 10305
imp 10305 10078
imp 10307 89
imp 10306 10308
spec 9678 3519 9687
mp 10307 2795 2795
intro 10311
intro 10312
mp 10309 10310 10313
intro 10314
dne 10315
spec 10303 1 2795
spec 6051 1 6052
mp 3520 10317 10318
intro 10319
mp 10305 10316 10320
mp 10078 10301 10321
mp 10048 10059 10322
mp 9981 10006 10323
mp 1506 9977 10324
intro 10325
mp 2275 2795 10326
imp 9773 9768
imp 9673 10328
imp 9826 9821
imp 9831 10330
all 10331
imp 9856 9851
imp 9861 10333
all 10334
all 10335
spec 2166 345 2795
spec 10336 142 10337
spec 10332 127 10338
spec 10329 1 10339
spec 9678 1 9687
mp 2217 2795 2795
intro 10342
intro 10343
mp 2219 10341 10344
intro 10345
dne 10346
= 1103 1536
imp 10348 89
all 10349
imp 10350 89
imp 9545 1959
imp 10351 10352
= 348 17
imp 10354 89
all 10355
imp 10356 89
imp 1506 1963
imp 10357 10358
all 10359
spec 1843 17 2795
spec 10360 69 10361
spec 10353 1 10362
= 69 69
spec 9556 5 2795
mp 10364 10365 6060
intro 10366
mp 9558 10363 10367
mp 2016 10368 2795
mp 1705 10347 10369
mp 2215 10340 10370
spec 9953 1 9962
mp 2231 2795 2795
intro 10373
intro 10374
mp 2233 10372 10375
intro 10376
dne 10377
= 575 1536
imp 10379 89
all 10380
imp 10381 89
imp 9545 1705
imp 10382 10383
= 1103 17
imp 10385 89
all 10386
imp 10387 89
imp 1506 1959
imp 10388 10389
all 10390
spec 1843 5 2795
spec 10391 69 10392
spec 10384 1 10393
= 3508 69
spec 9549 17 2795
mp 10395 10396 6061
intro 10397
mp 9551 10394 10398
mp 2016 10399 2795
mp 1506 10378 10400
mp 2229 10371 10401
intro 10402
mp 2276 10327 10403
intro 10404
gen 10405
mp 2280 9540 10406
intro 10407
intro 10408
intro 10409
intro 10410
gen 10411
gen 10412
gen 10413
gen 10414
gen 10415
mp 2291 9517 10416
intro 10417
imp 2078 1232
imp 10419 89
imp 10420 89
imp 270 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 457
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 1243 457
imp 10435 89
imp 10436 89
all 10437
imp 2653 2255
all 10439
all 10440
imp 10441 3401
imp 10442 89
imp 10443 89
imp 270 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 2210
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
+ 646 446
= 10458 449
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 2104 10466
imp 10467 89
spec 10455 59 2795
imp 2653 2184
all 10470
all 10471
imp 10472 8543
imp 10473 89
imp 10474 89
imp 270 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
= 1296 2658
imp 10484 89
all 10485
imp 10486 89
+ 2663 1294
= 17 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 10487 10493
imp 10494 89
imp 10495 89
imp 10441 10496
imp 10497 89
imp 10498 89
imp 270 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 5853 10507
imp 10483 10508
imp 4392 4173
imp 10510 89
imp 10511 89
imp 270 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 4154 9749
all 10521
all 10522
= 2080 4159
imp 10524 89
all 10525
imp 10526 89
+ 4164 1536
= 17 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10527 10533
imp 10534 89
imp 10535 89
imp 10523 10536
imp 10537 89
imp 10538 89
imp 270 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 8581 10547
imp 10520 10548
all 10549
imp 2878 1232
imp 10551 89
imp 10552 89
imp 270 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 1213 9905
all 10562
all 10563
imp 10564 2093
imp 10565 89
imp 10566 89
imp 270 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10561 10575
imp 3105 10576
all 10577
all 10578
* 3146 363
* 5 10580
s 10581
+ 10582 1
= 10583 297
imp 10584 89
all 10585
imp 10586 89
+ 302 10581
= 142 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 290 10595
imp 1213 10596
all 10597
all 10598
imp 10599 2093
imp 10600 89
imp 10601 89
imp 270 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 1243 10610
imp 3176 10611
all 10612
all 10613
all 10614
spec 2110 142 2795
spec 10615 127 10616
spec 10579 17 10617
spec 10550 5 10618
spec 10509 1 10619
mp 2058 10620 2795
mp 1243 10621 2795
mp 2104 2795 10622
+ 1536 2199
+ 17 2201
= 10624 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
+ 2422 2201
= 2200 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
+ 127 446
= 10641 449
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
+ 142 2199
= 10649 2202
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
+ 127 2199
= 10657 10625
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
+ 3680 2201
= 10624 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10664 10672
imp 10656 10673
+ 345 8691
= 10675 8693
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
+ 127 8691
+ 17 3178
= 10683 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
+ 1294 8691
+ 3680 3178
= 10692 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10691 10700
imp 10682 10701
all 10702
+ 271 5350
+ 142 3231
= 10704 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
+ 127 5350
+ 17 3231
= 10713 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
+ 3493 5350
+ 161 3231
= 10722 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10721 10730
imp 10712 10731
all 10732
all 10733
+ 345 9835
+ 142 9837
= 10735 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
+ 127 9835
+ 17 9837
= 10744 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
+ 1294 9835
+ 161 9837
= 10753 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10752 10761
imp 10743 10762
all 10763
all 10764
all 10765
spec 1445 345 2795
spec 10766 5 10767
spec 10734 51 10768
spec 10703 1 10769
spec 10674 51 10770
mp 10648 10771 2795
mp 456 10772 2795
subst 10640 59 59 6825 10773
subst 10632 2422 51 6402 10774
mp 10465 10623 10775
intro 10776
mp 10468 10469 10777
intro 10778
intro 10779
mp 10435 2795 8656
intro 10781
dne 10782
mp 456 10780 10783
intro 10784
mp 10435 2795 5988
intro 10786
dne 10787
mp 1243 10785 10788
intro 10789
mp 10436 10790 2795
mp 10457 2795 10791
intro 10792
gen 10793
mp 10438 2795 10794
intro 10795
dne 10796
intro 10797
mp 404 2795 2795
intro 10799
intro 10800
mp 406 2795 10801
intro 10802
dne 10803
mp 404 10798 10804
intro 10805
mp 393 2795 2795
intro 10807
intro 10808
mp 406 2795 10809
intro 10810
dne 10811
mp 393 10806 10812
intro 10813
mp 407 10814 2795
mp 10434 2795 10815
intro 10816
gen 10817
mp 409 2795 10818
intro 10819
dne 10820
intro 10821
intro 10822
gen 10823
gen 10824
gen 10825
gen 10826
mp 2167 10418 10827
intro 10828
spec 9562 1 2795
mp 709 10830 2795
mp 602 10831 2795
intro 10832
intro 10833
gen 10834
intro 10835
gen 10836
gen 10837
mp 2161 10829 10838
intro 10839
imp 2694 457
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10472 3401
imp 10846 89
imp 10847 89
imp 270 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 2210
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10856 89
all 10862
imp 3998 89
spec 1068 142 2795
spec 10864 17 10865
imp 4392 8570
imp 10867 89
imp 10868 89
imp 270 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 8701
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
spec 10880 1 2795
mp 10856 2795 2795
+ 1399 2199
= 10885 2202
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
+ 1399 2201
= 2200 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
+ 6019 3178
= 10683 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
+ 6019 8691
= 10909 10684
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 10691
imp 10908 10917
+ 142 5350
+ 127 3231
= 10919 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
= 10919 10714
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10721 10934
imp 10927 10935
all 10936
+ 142 9835
+ 127 9837
= 10938 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
= 10938 10745
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10752 10953
imp 10946 10954
all 10955
all 10956
spec 1099 271 2795
spec 10957 1 10958
spec 10937 64 10959
spec 10918 51 10960
= 10885 10625
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
= 8692 10901
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10916 10975
= 9807 10920
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10721 10983
all 10984
spec 1123 271 2795
spec 10985 64 10986
spec 10976 1 10987
* 127 51
+ 10989 3178
= 8692 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
refl 64
law 10998
= 10657 2202
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
+ 142 8691
= 11007 8693
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
+ 1397 8691
* 17 51
+ 11016 3178
= 11015 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11014 11024
+ 345 5350
= 11026 10920
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
+ 1881 5350
+ 1399 3231
= 11034 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11033 11042
all 11043
+ 1397 9835
+ 1399 9837
= 11045 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 10946 11053
all 11054
all 11055
spec 1411 271 2795
spec 11056 5 11057
spec 11044 51 11058
spec 11025 1 11059
mp 11006 11060 2795
subst 10997 64 64 10999 11061
subst 10916 52 1 8003 11062
mp 10968 10988 11063
mp 10900 10961 11064
s 6019
+ 11066 1
= 11067 2658
imp 11068 89
all 11069
imp 11070 89
+ 2663 6019
= 17 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 89
imp 10441 11080
imp 11081 89
imp 11082 89
imp 270 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 10441 8543
imp 11092 89
imp 11093 89
imp 270 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 10523 8881
imp 11103 89
imp 11104 89
imp 270 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 10523 8570
imp 11114 89
imp 11115 89
imp 270 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 2634
imp 11113 11125
imp 4013 9905
all 11127
all 11128
= 848 4019
imp 11130 89
all 11131
imp 11132 89
+ 4024 142
= 17 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11141 89
imp 11129 11142
imp 11143 89
imp 11144 89
imp 270 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11129 4484
imp 11154 89
imp 11155 89
imp 270 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 119
imp 11153 11165
all 11166
* 3146 3075
* 5 11168
s 11169
+ 11170 1
= 11171 297
imp 11172 89
all 11173
imp 11174 89
+ 302 11169
= 142 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 11175 11181
imp 11182 89
imp 290 11183
imp 1213 11184
all 11185
all 11186
imp 11187 1268
imp 11188 89
imp 11189 89
imp 270 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11187 1232
imp 11199 89
imp 11200 89
imp 270 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 119
imp 11198 11210
all 11211
all 11212
spec 1284 1461 2795
spec 11213 127 11214
spec 11167 17 11215
spec 11126 64 11216
mp 11102 11217 2795
imp 4445 11142
imp 11219 89
imp 11220 89
imp 270 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
= 2080 4019
imp 11230 89
all 11231
imp 11232 89
+ 4024 1536
= 17 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11233 11239
imp 11240 89
imp 11241 89
imp 11129 11242
imp 11243 89
imp 11244 89
imp 270 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 5003 11253
imp 11229 11254
all 11255
imp 11187 2093
imp 11257 89
imp 11258 89
imp 270 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 3961 11267
imp 3176 11268
all 11269
all 11270
* 3199 363
* 5 11272
s 11273
+ 11274 1
= 11275 297
imp 11276 89
all 11277
imp 11278 89
+ 302 11273
= 142 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 290 11287
imp 1213 11288
all 11289
all 11290
imp 11291 2093
imp 11292 89
imp 11293 89
imp 270 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 1243 11302
imp 3229 11303
all 11304
all 11305
all 11306
spec 2110 345 2795
spec 11307 142 11308
spec 11271 127 11309
spec 11256 1 11310
spec 10549 5 11311
mp 10856 11312 2795
mp 2683 11313 2795
mp 11091 11218 11314
subst 8700 17 64 11315 2795
mp 10892 11065 11316
mp 2209 10884 11317
intro 11318
mp 10858 10883 11319
intro 11320
mp 10882 2795 11321
intro 11322
gen 11323
mp 10863 10866 11324
intro 11325
dne 11326
intro 11327
mp 456 11328 10783
intro 11329
mp 1243 11330 10788
intro 11331
mp 10436 11332 2795
mp 10861 2795 11333
intro 11334
gen 11335
mp 10438 2795 11336
intro 11337
dne 11338
intro 11339
mp 2143 2795 10801
intro 11341
dne 11342
mp 404 11340 11343
intro 11344
mp 2142 2795 2795
intro 11346
intro 11347
mp 2143 2795 11348
intro 11349
dne 11350
mp 2142 11345 11351
intro 11352
mp 2144 11353 2795
mp 10845 2795 11354
intro 11355
gen 11356
mp 2146 2795 11357
intro 11358
dne 11359
intro 11360
intro 11361
gen 11362
gen 11363
gen 11364
gen 11365
mp 2158 10840 11366
intro 11367
imp 3343 431
all 11369
all 11370
imp 11371 5367
imp 11372 89
imp 11373 89
imp 270 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 3343 2075
all 11383
all 11384
= 2080 3352
imp 11386 89
all 11387
imp 11388 89
+ 3357 1536
= 17 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11389 11395
imp 11396 89
imp 11397 89
imp 11385 11398
imp 11399 89
imp 11400 89
imp 270 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 4797 11409
imp 11382 11410
all 11411
all 11412
imp 2108 11413
all 11414
imp 2994 2967
imp 11416 89
imp 11417 89
imp 270 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 530 2128
all 11427
all 11428
= 2080 257
imp 11430 89
all 11431
imp 11432 89
+ 262 1536
= 17 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
imp 11441 89
imp 11429 11442
imp 11443 89
imp 11444 89
imp 270 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 4823 11453
imp 11426 11454
all 11455
all 11456
ind 2108
imp 530 2075
all 11459
all 11460
imp 11461 1170
imp 11462 89
imp 11463 89
imp 270 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 64 51
spec 4871 5 4872
mp 11426 11474 2795
subst 1657 5 51 11475 3752
= 55 51
subst 2378 1 51 4892 3758
subst 11477 51 1 11478 6402
subst 11473 51 5 11476 11479
subst 6823 59 51 11480 6825
spec 561 646 2795
subst 11472 51 59 11481 11482
intro 11483
intro 11484
gen 11485
gen 11486
mp 11457 11458 11487
= 17 5887
imp 11489 89
imp 10856 11490
imp 11491 89
imp 11492 89
all 11493
imp 2718 2184
all 11495
all 11496
imp 11497 5448
imp 11498 89
imp 11499 89
imp 270 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
= 5 3503
imp 11509 89
imp 10877 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11508 11515
imp 1026 2875
all 11517
all 11518
imp 11519 1198
imp 11520 89
imp 11521 89
imp 270 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 3961 5035
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11530 11535
all 11536
spec 1254 142 2795
spec 11537 17 11538
spec 11516 5 11539
mp 11382 11540 2795
imp 2718 2255
all 11542
all 11543
+ 1462 1
= 11545 2725
imp 11546 89
all 11547
imp 11548 89
+ 2730 1461
= 17 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 89
imp 11544 11558
imp 11559 89
imp 11560 89
imp 270 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 8581 11490
imp 11570 89
imp 11571 89
all 11572
imp 5003 11510
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 3871 11578
spec 11537 127 11538
spec 11579 5 11580
mp 4956 11581 2795
imp 3256 9749
all 11583
all 11584
* 271 345
s 11586
+ 11587 1
= 11588 3263
imp 11589 89
all 11590
imp 11591 89
+ 3268 11586
= 17 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11592 11598
imp 11599 89
imp 11600 89
imp 11585 11601
imp 11602 89
imp 11603 89
imp 270 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 3904 9905
all 11613
all 11614
imp 11615 3924
imp 11616 89
imp 11617 89
imp 270 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
* 59 11586
= 1 1536
* 69 1453
= 1244 11629
refl 127
law 11631
subst 3719 127 1139 2795 11632
= 3329 11629
subst 1638 17 5887 2795 4008
* 3328 1139
= 11636 1
* 345 271
* 5 11638
* 1 11639
= 1 11629
= 11629 1
* 64 11638
spec 3511 11638 3513
* 64 11586
* 3508 1453
= 11646 3509
spec 3540 345 3541
refl 11645
law 11649
subst 11647 11586 11638 11648 11650
* 1 1453
= 11629 11652
refl 11627
law 11654
subst 11653 59 64 3522 11655
subst 11642 11645 11643 11651 11656
subst 11642 11643 11640 11644 11657
subst 11641 11627 11640 11658 11655
* 1 11638
* 5 11660
* 5 9623
* 17 11662
= 11663 1
* 59 11638
* 69 9623
* 1 9623
= 11666 11667
refl 11665
law 11669
subst 11668 59 64 3522 11670
= 1 11666
spec 84 11638 3532
subst 11672 11665 11661 11673 11670
subst 11664 11665 11643 11671 11674
subst 11664 11643 11640 11644 11675
* 271 5887
* 5 11677
* 291 1139
* 17 11679
= 11680 70
= 11679 1
* 1 11586
* 5 1453
= 11684 59
refl 11683
law 11686
subst 11685 11586 11638 11648 11687
* 3503 345
spec 3569 345 3570
* 396 345
* 446 271
= 11692 3503
refl 11691
law 11694
subst 11693 396 3503 3542 11695
= 1 11692
spec 3581 345 3587
subst 11697 11691 11677 11698 11695
subst 11682 11691 11689 11696 11699
subst 11682 11689 11683 11690 11700
subst 11682 11683 11660 11688 11701
refl 11678
law 11703
subst 11681 11677 11660 11702 11704
spec 3547 5887 3548
subst 11637 11678 11661 11705 11706
subst 11637 11661 11640 11676 11707
subst 11637 11640 11627 11659 11708
subst 11634 5887 17 11635 11709
subst 11630 1139 127 11633 11710
refl 646
law 11712
subst 11628 646 11627 11711 11713
* 127 2239
s 11715
+ 11716 1
= 11717 3910
imp 11718 89
all 11719
imp 11720 89
+ 3915 11715
= 17 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11721 11727
imp 11728 89
imp 11729 89
imp 11615 11730
imp 11731 89
imp 11732 89
imp 270 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11164 11741
imp 275 11184
all 11743
all 11744
imp 11745 333
imp 11746 89
imp 11747 89
imp 270 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 1026 11184
all 11757
all 11758
* 127 9733
s 11760
+ 11761 1
= 11762 1035
imp 11763 89
all 11764
imp 11765 89
+ 1040 11760
= 17 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 11774 89
imp 11759 11775
imp 11776 89
imp 11777 89
imp 270 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11756 11786
all 11787
spec 1063 11586 2795
spec 11788 142 11789
spec 11742 59 11790
= 2722 4019
imp 11792 89
all 11793
imp 11794 89
+ 4024 345
= 17 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11795 11801
imp 11802 89
imp 11803 89
imp 4445 11804
imp 11805 89
imp 11806 89
imp 270 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
= 1296 4019
imp 11816 89
all 11817
imp 11818 89
+ 4024 1294
= 17 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
imp 11827 89
imp 11129 11828
imp 11829 89
imp 11830 89
imp 270 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 5003 11839
imp 11815 11840
imp 4056 11184
all 11842
all 11843
= 2080 4061
imp 11845 89
all 11846
imp 11847 89
+ 4066 1536
= 17 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11848 11854
imp 11855 89
imp 11856 89
imp 11844 11857
imp 11858 89
imp 11859 89
imp 270 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 4086 11868
imp 4525 11869
all 11870
spec 11871 5 2795
spec 11841 1 11872
mp 10520 11873 2795
mp 8581 11874 2795
mp 10547 11791 11875
subst 11626 11627 646 11714 11876
intro 11877
mp 11489 2795 2795
intro 11879
intro 11880
mp 11570 2795 11881
intro 11882
dne 11883
mp 11489 11878 11884
intro 11885
mp 8581 2795 2795
intro 11887
intro 11888
mp 11570 2795 11889
intro 11890
dne 11891
mp 8581 11886 11892
intro 11893
mp 11571 11894 2795
mp 11612 2795 11895
intro 11896
gen 11897
mp 11573 11582 11898
intro 11899
dne 11900
intro 11901
mp 11491 2795 11881
intro 11903
dne 11904
mp 11489 11902 11905
intro 11906
intro 10884
intro 11908
mp 11491 2795 11909
intro 11910
dne 11911
mp 10856 11907 11912
intro 11913
mp 11492 11914 2795
mp 11569 2795 11915
intro 11916
gen 11917
mp 11494 11541 11918
intro 11919
dne 11920
intro 11921
intro 11922
gen 11923
gen 11924
intro 11925
gen 11926
mp 11415 11488 11927
gen 11928
gen 11929
mp 2111 11368 11930
intro 11931
spec 53 17 2795
= 59 163
imp 11934 89
all 11935
imp 11936 89
imp 709 1992
imp 602 11938
all 11939
imp 11940 89
imp 1988 11941
imp 11942 89
imp 11943 89
imp 97 11944
imp 11945 89
= 55 127
imp 11947 89
all 11948
imp 11949 89
imp 786 1992
imp 709 11951
all 11952
imp 11953 89
imp 11950 11954
imp 11955 89
imp 11956 89
imp 1988 11957
imp 11958 89
= 59 1536
imp 11960 89
all 11961
imp 11962 89
= 59 9279
imp 11964 89
all 11965
imp 11966 89
imp 11963 11967
imp 6033 11968
imp 11959 11969
= 55 142
imp 11971 89
all 11972
imp 11973 89
imp 665 1992
imp 786 11975
all 11976
imp 11977 89
imp 11974 11978
imp 11979 89
imp 11980 89
imp 11950 11981
imp 11982 89
= 59 11016
imp 11984 89
all 11985
imp 11986 89
imp 1889 11987
imp 1893 11988
imp 11983 11989
all 11990
imp 1871 786
imp 665 11992
all 11993
imp 11994 89
imp 1863 11995
imp 11996 89
imp 11997 89
imp 1867 11998
imp 11999 89
imp 1885 1893
imp 1889 12001
imp 12000 12002
all 12003
all 12004
spec 1900 1 2795
spec 1899 5 12006
spec 12005 51 12007
spec 11991 17 12008
spec 11970 1 12009
spec 2003 1 2795
spec 2002 5 12011
mp 2031 12012 2795
mp 11946 12010 12013
= 3519 70
spec 11935 17 2795
subst 8431 70 3519 10318 8428
mp 12015 12016 12017
intro 12018
mp 11937 12014 12019
mp 2035 12020 2795
subst 1506 11016 17 11933 12021
intro 12022
mp 2036 2795 12023
= 70 1101
imp 12025 89
all 12026
imp 12027 89
imp 1931 12028
spec 585 17 6067
spec 12029 5 12030
mp 709 12031 2795
intro 12032
mp 2037 12024 12033
intro 12034
intro 12035
gen 12036
gen 12037
gen 12038
mp 2044 11932 12039
intro 12040
= 51 0
imp 12042 99
= 249 51
imp 12044 89
all 12045
imp 12046 89
= 7 51
imp 12048 89
all 12049
imp 12050 89
* 51 69
+ 12052 1
= 12053 69
imp 12054 89
imp 12051 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12047 12060
imp 12061 89
imp 12043 12062
imp 12063 89
imp 786 11938
all 12065
imp 12066 89
imp 1988 12067
imp 12068 89
imp 12069 89
imp 11950 12070
imp 12071 89
imp 12042 206
+ 256 1
= 12074 646
imp 12075 89
imp 12051 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12047 12081
imp 12082 89
imp 12073 12083
imp 12084 89
imp 1959 6186
all 12086
imp 12087 89
imp 1506 12088
imp 12089 89
imp 12090 89
imp 1705 12091
imp 12092 89
imp 12085 12093
imp 12072 12094
= 70 345
imp 12096 89
all 12097
imp 12098 89
imp 1871 1936
all 12100
imp 12101 89
imp 1935 12102
imp 12103 89
imp 12104 89
imp 12099 12105
imp 12106 89
= 513 1294
imp 12108 89
imp 512 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 566 12114
imp 12115 89
imp 1763 12116
imp 12117 89
imp 2829 1964
all 12119
imp 12120 89
imp 1705 12121
imp 12122 89
imp 12123 89
imp 1963 12124
imp 12125 89
imp 12118 12126
imp 12107 12127
all 12128
all 12129
spec 1977 5 2795
spec 12130 1 12131
spec 1975 51 12132
spec 12095 59 12133
imp 786 1982
all 12135
imp 786 1993
all 12137
imp 12138 89
imp 97 12139
imp 12140 89
imp 12141 89
imp 11950 12142
imp 12143 89
imp 12136 12144
spec 2003 5 2795
spec 12145 1 12146
mp 1984 12147 2795
mp 2001 12134 12148
* 51 59
+ 12150 0
= 12151 59
imp 12152 89
imp 12047 12153
imp 12154 89
= 69 0
imp 12042 12156
* 51 646
+ 12158 1
= 12159 646
imp 12160 89
imp 12051 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12047 12166
imp 12167 89
imp 12157 12168
imp 12169 89
imp 12057 12170
imp 12042 1565
+ 3680 1
= 12173 1536
imp 12174 89
imp 12051 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12047 12180
imp 12181 89
imp 12172 12182
imp 12183 89
imp 12078 12184
all 12185
= 1571 1461
imp 12187 89
imp 1570 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 782 12193
imp 12194 89
imp 1566 12195
imp 12196 89
imp 1948 12197
all 12198
all 12199
spec 1605 59 2795
spec 12200 51 12201
spec 12186 59 12202
spec 12171 0 12203
spec 489 0 2795
mp 12047 2795 12205
+ 12052 0
= 12207 1
+ 64 0
add0 64
law 12210
= 12207 6360
= 12052 1
* 51 64
spec 56 64 2795
= 12052 55
refl 12150
law 12217
subst 12216 59 64 3522 12218
subst 12213 12214 64 12215 12219
refl 12151
law 12221
subst 12212 12150 64 12220 12222
subst 12208 12209 64 12211 12223
subst 12208 64 59 6826 12224
mp 12152 12206 12225
intro 12226
mp 12155 12204 12227
mp 12064 12149 12228
intro 12229
gen 12230
gen 12231
mp 2028 12041 12232
intro 12233
spec 97 5 2795
mp 1988 2795 12235
mp 97 2795 8308
spec 1980 1 2795
spec 1979 51 12238
mp 1182 12239 10832
intro 12240
intro 12241
gen 12242
mp 1995 12237 12243
intro 12244
mp 1998 12236 12245
intro 12246
intro 12247
gen 12248
gen 12249
mp 2004 12234 12250
intro 12251
gen 6129
gen 12253
mp 1981 12252 12254
intro 12255
mp 1941 2795 2795
intro 12257
intro 12258
mp 1943 2795 12259
intro 12260
dne 12261
mp 1935 2795 2795
intro 12263
intro 12264
mp 1940 12262 12265
intro 12266
dne 12267
spec 10355 1 2795
= 127 208
imp 12270 89
all 12271
spec 213 17 2795
mp 1854 12273 2795
= 346 17
* 346 208
= 12276 235
* 7063 208
= 12278 5192
= 7063 127
imp 12279 12280
* 4583 208
= 12282 236
= 4583 5
imp 12283 12284
all 12285
spec 244 346 2795
spec 12286 17 12287
spec 12281 1 12288
* 7063 1
= 12290 575
* 7063 142
= 12292 1
* 345 163
* 271 161
= 12295 1
= 11586 1
spec 5241 17 5242
imp 1798 1564
= 6902 11586
imp 12300 89
imp 1545 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 657 12306
imp 12307 89
imp 12299 12308
imp 12309 89
= 1103 11586
imp 12311 89
all 12312
imp 12313 89
= 348 1453
imp 12315 89
all 12316
imp 12317 89
= 142 0
imp 12319 206
= 249 345
imp 12321 89
all 12322
imp 12323 89
= 7 271
imp 12325 89
all 12326
imp 12327 89
+ 346 1
= 12329 1453
imp 12330 89
imp 12328 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12324 12336
imp 12337 89
imp 12320 12338
imp 12339 89
imp 12340 12311
imp 12318 12341
= 345 0
imp 12343 206
= 249 271
imp 12345 89
all 12346
imp 12347 89
= 7 291
imp 12349 89
all 12350
imp 12351 89
+ 394 1
= 12353 17
imp 12354 89
imp 12352 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12348 12360
imp 12361 89
imp 12344 12362
imp 12363 89
imp 12364 1960
imp 5925 12365
all 12366
spec 1621 127 2795
spec 12367 1461 12368
spec 12342 17 12369
= 1103 271
imp 12371 89
all 12372
imp 12373 89
= 348 291
imp 12375 89
all 12376
imp 12377 89
= 348 446
imp 12379 89
all 12380
imp 12381 89
imp 12378 12382
= 396 69
imp 12384 89
all 12385
imp 12386 89
imp 5925 12387
all 12388
spec 586 127 2795
spec 12389 345 12390
spec 12383 142 12391
= 1103 345
imp 12393 89
all 12394
imp 12395 89
imp 1871 665
imp 5929 12397
all 12398
imp 12399 89
imp 12396 12400
imp 12401 89
imp 12402 89
imp 12374 12403
mp 12374 2795 2795
intro 12405
intro 12406
mp 12404 2795 12407
intro 12408
dne 12409
mp 12374 12392 12410
mp 12314 12370 12411
mp 12310 12412 2795
subst 11628 646 1461 12413 11713
subst 12297 646 1399 12298 12414
= 12295 396
refl 12294
law 12417
subst 12416 163 142 2795 12418
subst 12296 1461 1399 12415 12419
* 5 1030
= 1 12295
* 345 5230
* 271 1397
= 12424 1
* 5 1294
* 17 2300
= 12427 70
= 396 3503
spec 66 345 2795
spec 12429 127 12430
refl 12426
law 12432
subst 12428 1294 1030 12431 12433
* 531 127
* 17 271
* 12436 1
* 17 396
= 12437 12438
spec 3530 345 3531
spec 12439 127 12440
* 346 127
= 12292 5240
spec 12429 5 12430
refl 12442
law 12445
subst 12443 346 531 12444 12446
= 1 12292
* 271 70
= 12290 12449
all 3581
spec 86 345 2795
spec 12451 5 12452
spec 12450 127 12453
subst 12448 12442 12423 12454 12446
subst 12425 12442 12435 12447 12455
subst 12425 12435 12426 12441 12456
subst 12425 12426 12421 12434 12457
subst 12416 163 5230 5243 12418
subst 12296 12423 12421 12458 12459
subst 12422 12294 12421 12460 12418
* 12436 142
= 12462 1
subst 12463 12426 12421 12434 12441
subst 12293 12435 12421 12464 12447
subst 12293 12421 12294 12461 12465
subst 12293 12294 1399 12420 12466
subst 12291 127 208 2795 12467
mp 12277 12289 12468
mp 12275 2795 12469
intro 12470
gen 12471
mp 12272 12274 12472
intro 12473
dne 12474
mp 1956 12269 12475
intro 12476
mp 10357 2795 12477
intro 12478
gen 12479
mp 1934 12268 12480
intro 12481
dne 12482
mp 1959 2795 12483
mp 1931 2795 2795
intro 12485
intro 12486
mp 1943 2795 12487
intro 12488
dne 12489
spec 10386 1 2795
= 1101 17
* 1101 208
= 12493 235
* 3671 208
= 12495 5192
= 3671 127
imp 12496 12497
* 3493 208
= 12499 236
= 3493 5
imp 12500 12501
all 12502
spec 244 1101 2795
spec 12503 17 12504
spec 12498 1 12505
= 9572 575
* 3671 142
= 12508 1
* 163 142
* 161 345
= 12511 1
= 12511 5887
refl 12510
law 12514
subst 12513 163 345 2795 12515
subst 12512 1461 1399 12415 12516
* 5 6019
= 1 12511
* 5230 142
spec 5234 142 5235
subst 12513 163 5230 5243 12515
subst 12512 12520 12518 12521 12522
subst 12519 12510 12518 12523 12515
* 5902 127
* 1881 142
= 12526 1
* 5 1536
* 17 1461
= 12529 70
refl 12528
law 12531
subst 12530 1536 6019 10297 12532
* 1881 1
* 17 348
= 12534 12535
spec 3530 142 3531
spec 12536 127 12537
subst 12527 12528 12518 12533 12538
= 12508 5240
spec 9287 5 9288
* 1101 127
refl 12542
law 12543
subst 12540 1101 5902 12541 12544
subst 12509 12525 12518 12539 12545
subst 12509 12518 12510 12524 12546
subst 12509 12510 1399 12517 12547
subst 12507 127 208 2795 12548
mp 12494 12506 12549
mp 12492 2795 12550
intro 12551
gen 12552
mp 12272 12274 12553
intro 12554
dne 12555
mp 1702 12491 12556
intro 12557
mp 10388 2795 12558
intro 12559
gen 12560
mp 1930 12490 12561
intro 12562
dne 12563
mp 1705 2795 12564
= 348 531
imp 12566 89
all 12567
imp 12568 89
= 348 1139
imp 12570 89
all 12571
imp 12572 89
imp 12404 89
= 348 271
imp 12575 89
all 12576
imp 12577 89
= 59 363
imp 12579 89
all 12580
imp 12581 89
imp 5929 1871
imp 12582 12583
all 12584
imp 12585 89
imp 12578 12586
imp 12587 89
imp 12588 89
imp 12378 12589
imp 12590 89
= 59 3328
imp 12592 89
all 12593
imp 12594 89
= 59 12436
imp 12596 89
all 12597
imp 12598 89
imp 12599 1885
imp 12595 12600
imp 12591 12601
= 396 363
imp 12603 89
all 12604
imp 12605 89
= 396 291
imp 12607 89
all 12608
imp 12609 89
imp 12582 5929
imp 5167 12611
all 12612
imp 12613 89
imp 12610 12614
imp 12615 89
imp 12616 89
imp 12606 12617
imp 12618 89
= 59 5209
imp 12620 89
all 12621
imp 12622 89
imp 12595 12599
imp 12623 12624
imp 12619 12625
all 12626
= 575 415
imp 12628 89
all 12629
imp 12630 89
= 575 363
imp 12632 89
all 12633
imp 12634 89
= 59 2168
imp 12636 89
all 12637
imp 12638 89
imp 5167 786
imp 12639 12640
all 12641
imp 12642 89
imp 12635 12643
imp 12644 89
imp 12645 89
imp 12631 12646
imp 12647 89
= 59 5227
imp 12649 89
all 12650
imp 12651 89
imp 12623 1893
imp 12652 12653
imp 12648 12654
all 12655
all 12656
= 575 2168
imp 12658 89
all 12659
imp 12660 89
= 59 2859
imp 12662 89
all 12663
imp 12664 89
imp 12665 1872
all 12666
imp 12667 89
imp 1867 12668
imp 12669 89
imp 12670 89
imp 12661 12671
imp 12672 89
* 17 2168
= 59 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 1894
imp 12673 12679
all 12680
all 12681
all 12682
spec 1900 345 2795
spec 12683 142 12684
spec 12657 127 12685
spec 12627 1 12686
spec 12602 142 12687
mp 12574 12688 2795
spec 12429 1 12430
= 1 394
refl 348
law 12692
subst 12691 348 5 2795 12693
subst 1552 348 5887 12690 12694
subst 2829 5 5887 12695 2795
mp 12573 12689 12696
spec 12567 1 2795
spec 9287 1 9288
mp 5241 12698 12699
intro 12700
mp 12569 12697 12701
spec 1728 1 2795
= 345 208
imp 12704 89
all 12705
imp 12319 89
spec 213 142 2795
mp 12707 12708 2795
= 1101 127
= 12493 5192
* 142 208
= 12495 12712
= 3671 142
imp 12713 12714
spec 12503 127 12504
spec 12715 1 12716
= 9572 1103
* 3671 271
= 12719 1
* 1461 5
* 11586 17
= 12722 1
* 1453 5
* 2112 17
= 12725 1
* 291 394
* 363 3559
= 12728 1
* 291 1881
* 127 271
* 363 12731
= 12732 1
* 3559 345
* 4624 271
= 12735 3503
refl 12734
law 12737
subst 12736 3559 127 2795 12738
* 345 291
* 17 12740
= 1 12735
= 12735 1
* 3328 345
* 5220 271
= 12745 1
* 17 7617
* 127 2292
= 12748 575
= 2201 5067
spec 66 291 2795
spec 12750 345 12751
refl 12747
law 12753
subst 12749 7617 12740 12752 12754
* 5220 1
* 127 2201
= 12756 12757
* 1101 1
* 142 59
= 12759 12760
all 12761
spec 86 17 2795
spec 12762 291 12763
spec 12758 345 12764
subst 12746 12747 12741 12755 12765
spec 12750 17 12751
subst 12736 3559 3328 12767 12738
subst 12743 12744 12741 12766 12768
subst 12742 12734 12741 12769 12738
* 4624 1
* 363 575
= 12771 12772
* 8691 1
* 415 59
= 12774 12775
all 12776
spec 86 291 2795
spec 12777 17 12778
spec 12773 345 12779
subst 12742 12734 12730 12780 12738
subst 12733 12734 12744 12768 12781
subst 12733 12744 12747 12765 12782
subst 12733 12747 12741 12755 12783
subst 12733 12741 12734 12770 12784
subst 12733 12734 1030 12739 12785
= 12728 2201
refl 12727
law 12788
subst 12787 394 1881 2795 12789
subst 12729 12730 1030 12786 12790
= 1 12728
* 363 3328
= 12793 1
* 17 2112
= 12795 70
spec 12750 271 12751
refl 11684
law 12798
subst 12796 1453 9623 12797 12799
* 292 271
* 5209 1
* 17 2201
= 12802 12803
spec 3530 291 3531
spec 12804 271 12805
* 363 17
* 12807 291
= 12808 3517
spec 12750 5 12751
refl 11692
law 12811
subst 12809 446 292 12810 12812
= 1 12808
* 12807 1
* 363 70
= 12815 12816
spec 12777 5 12778
spec 12817 271 12818
subst 12814 11692 11679 12819 12812
subst 12794 11692 12801 12813 12820
subst 12794 12801 11684 12806 12821
subst 12794 11684 11662 12800 12822
subst 12787 394 1139 3562 12789
subst 12729 11679 11662 12823 12824
subst 12792 12727 11662 12825 12789
* 9623 5
* 291 363
* 12828 17
= 12829 1
* 271 292
* 291 5209
= 12832 1
* 1139 291
spec 3547 291 3548
* 394 291
* 3559 363
= 12837 5067
refl 12836
law 12839
subst 12838 394 1139 3562 12840
= 1 12837
* 3559 1
* 291 70
= 12843 12844
spec 3585 5 3586
spec 12845 291 12846
subst 12842 12836 12831 12847 12840
subst 12833 12836 12834 12841 12848
subst 12833 12834 11662 12835 12849
* 271 446
* 291 12807
= 12852 448
refl 12851
law 12854
subst 12853 446 292 12810 12855
* 12828 1
* 291 2201
= 12857 12858
spec 3585 291 3586
spec 12859 5 12860
subst 12830 12851 12831 12856 12861
subst 12830 12831 11662 12850 12862
= 12725 3519
refl 12724
law 12865
subst 12864 1453 9623 12797 12866
subst 12726 12827 11662 12863 12867
subst 12726 11662 12727 12826 12868
subst 12726 12727 1030 12791 12869
= 12722 3519
imp 12343 12319
+ 11586 1
= 12873 2112
imp 12874 89
imp 12352 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12348 12880
imp 12881 89
imp 12872 12882
imp 12883 89
= 396 2112
imp 12885 89
all 12886
imp 12887 89
= 448 2059
imp 12889 89
all 12890
imp 12891 89
= 271 0
imp 12893 206
= 249 291
imp 12895 89
all 12896
imp 12897 89
= 7 363
imp 12899 89
all 12900
imp 12901 89
+ 446 1
= 12903 2059
imp 12904 89
imp 12902 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12898 12910
imp 12911 89
imp 12894 12912
imp 12913 89
imp 12914 12885
imp 12892 12915
= 2201 17
imp 12917 89
all 12918
imp 12919 89
imp 5137 206
= 7 415
imp 12922 89
all 12923
imp 12924 89
+ 2199 1
= 12926 17
imp 12927 89
imp 12925 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 5144 12933
imp 12934 89
imp 12921 12935
imp 12936 89
imp 12937 2890
imp 12920 12938
all 12939
spec 1621 345 2795
spec 12940 1453 12941
spec 12916 142 12942
= 448 415
imp 12944 89
all 12945
imp 12946 89
= 448 8691
imp 12948 89
all 12949
imp 12950 89
imp 12947 12951
= 2201 69
imp 12953 89
all 12954
imp 12955 89
imp 12920 12956
all 12957
spec 586 345 2795
spec 12958 291 12959
spec 12952 271 12960
mp 12606 2795 2795
intro 12962
intro 12963
mp 12618 2795 12964
intro 12965
dne 12966
mp 12606 12961 12967
mp 12888 12943 12968
mp 12884 12969 2795
refl 12721
law 12971
subst 12871 1461 1453 12970 12972
subst 12723 12724 1030 12870 12973
* 5 9631
= 1 12722
* 9631 5
* 11638 17
= 12978 1
* 142 531
* 345 12436
= 12981 1
* 5902 345
spec 12536 345 12537
* 1101 345
= 12719 3503
refl 12985
law 12987
subst 12986 1101 5902 12541 12988
= 1 12719
* 345 70
= 9572 12991
* 394 1
= 12993 3496
all 12994
spec 86 142 2795
spec 12995 5 12996
spec 12992 345 12997
subst 12990 12985 12980 12998 12988
subst 12982 12985 12983 12989 12999
subst 12982 12983 12975 12984 13000
* 142 346
* 345 7063
= 13003 348
refl 13002
law 13005
subst 13004 346 531 12444 13006
* 11638 1
* 345 396
= 13008 13009
spec 12995 345 12996
spec 13010 5 13011
subst 12979 13002 12980 13007 13012
subst 12979 12980 12975 13001 13013
spec 12429 142 12430
subst 12871 1461 9631 13015 12972
subst 12723 12977 12975 13014 13016
subst 12976 12721 12975 13017 12972
subst 12720 12983 12975 12984 12989
subst 12720 12975 12721 13018 13019
subst 12720 12721 1030 12974 13020
subst 12718 345 208 2795 13021
mp 12711 12717 13022
mp 12710 2795 13023
intro 13024
gen 13025
mp 12706 12709 13026
intro 13027
dne 13028
mp 576 12703 13029
intro 13030
mp 1730 2795 13031
intro 13032
gen 13033
mp 5905 12702 13034
intro 13035
dne 13036
mp 579 2795 13037
intro 13038
gen 13039
mp 1962 2795 13040
intro 13041
dne 13042
intro 13043
intro 13044
gen 13045
mp 1966 12565 13046
intro 13047
mp 1969 12484 13048
intro 13049
mp 1972 2795 13050
intro 13051
imp 1963 1506
imp 2829 13053
all 13054
imp 13055 89
imp 1959 13056
imp 13057 89
imp 13058 89
imp 1963 13059
imp 13060 89
= 1913 1536
imp 13062 89
imp 1911 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 1907 13068
imp 13069 89
imp 1903 13070
imp 13071 89
= 1913 1461
imp 13073 89
imp 1911 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 1907 13079
imp 13080 89
imp 1903 13081
imp 13082 89
imp 13083 206
spec 1926 646 2795
spec 13084 1 13085
imp 206 1565
+ 3508 1
= 13088 1461
imp 13089 89
imp 414 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 253 13095
imp 13096 89
imp 13087 13097
imp 13098 89
subst 13099 5 0 2795 2795
mp 13072 13086 13100
subst 2378 1 0 13101 3758
= 575 0
imp 13103 89
all 13104
imp 13105 89
imp 1959 2364
imp 1963 13107
all 13108
imp 13109 89
imp 13106 13110
imp 13111 89
imp 3756 89
all 13113
imp 13114 89
spec 102 127 2795
mp 13115 2795 13116
spec 102 17 2795
mp 13106 2795 13118
imp 2829 1959
imp 12374 13120
spec 10360 142 10361
spec 13121 1 13122
mp 1863 2795 2795
intro 13124
intro 13125
mp 1879 2795 13126
intro 13127
dne 13128
mp 1863 13123 13129
mp 1963 13130 2795
subst 602 17 0 2795 13131
intro 13132
intro 13133
gen 13134
mp 13109 13119 13135
intro 13136
mp 13112 13117 13137
intro 13138
subst 13061 0 1 13102 13139
mp 1972 2795 13140
intro 13141
mp 2399 13052 13142
intro 13143
dne 13144
intro 13145
intro 13146
gen 13147
gen 13148
gen 13149
gen 13150
mp 1978 12256 13151
intro 13152
mp 1903 2795 2795
intro 13154
intro 13155
mp 1923 2795 13156
intro 13157
dne 13158
mp 1902 13159 3771
intro 13160
gen 13161
gen 13162
mp 1927 13153 13163
intro 13164
= 59 12731
imp 13166 89
all 13167
imp 13168 89
= 59 1030
imp 13170 89
all 13171
imp 13172 89
= 59 9235
imp 13174 89
all 13175
imp 13176 89
= 59 10015
imp 13178 89
all 13179
imp 13180 89
imp 13181 602
imp 13177 13182
all 13183
imp 13184 89
imp 13173 13185
imp 13186 89
imp 13187 89
imp 13169 13188
imp 13189 89
imp 13190 89
all 13191
* 345 363
= 59 13193
imp 13194 89
all 13195
imp 13196 89
imp 13197 1676
all 13198
imp 13199 89
imp 602 13200
imp 13201 89
imp 13202 89
imp 13177 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
spec 1838 5902 2795
spec 13208 5230 13209
= 70 6019
imp 13211 89
all 13212
imp 13213 89
= 575 1030
imp 13215 89
all 13216
imp 13217 89
= 575 12731
imp 13219 89
all 13220
imp 13221 89
mp 13187 2795 2795
intro 13223
intro 13224
mp 13189 2795 13225
intro 13226
dne 13227
mp 13184 2795 2795
intro 13229
intro 13230
mp 13186 13228 13231
intro 13232
dne 13233
spec 13183 17 13234
= 1881 1881
spec 13220 345 2795
refl 1881
law 13238
mp 13236 13237 13239
intro 13240
mp 13222 13235 13241
= 1397 1397
spec 13216 142 2795
refl 1397
law 13245
mp 13243 13244 13246
intro 13247
mp 13218 13242 13248
= 575 9631
imp 13250 89
all 13251
imp 13252 89
= 70 9631
imp 13254 89
all 13255
imp 13256 89
imp 1705 1959
imp 1730 13258
spec 10360 5 10361
spec 13259 6019 13260
= 575 10015
imp 13262 89
all 13263
imp 13264 89
= 575 9235
imp 13266 89
all 13267
imp 13268 89
= 59 12740
imp 13270 89
all 13271
imp 13272 89
imp 13273 709
imp 13197 13274
= 70 10015
imp 13276 89
all 13277
imp 13278 89
all 13275
imp 13280 89
imp 13279 13281
= 70 9235
imp 13283 89
all 13284
imp 13285 89
imp 13282 89
imp 13287 89
imp 13286 13288
mp 13287 2795 2795
intro 13290
intro 13291
mp 13289 2795 13292
intro 13293
dne 13294
mp 13280 2795 2795
intro 13296
intro 13297
mp 13282 13295 13298
intro 13299
dne 13300
spec 13275 17 13301
mp 13269 13302 2795
mp 13265 13303 2795
mp 579 13261 13304
= 59 11638
imp 13306 89
all 13307
imp 13308 89
= 9572 346
imp 13310 89
all 13311
imp 13312 89
imp 1506 13313
= 12290 394
imp 13315 89
all 13316
imp 13317 89
imp 1506 13318
all 13319
spec 1852 127 2795
spec 13320 1 13321
spec 13314 142 13322
mp 12588 2795 2795
intro 13324
intro 13325
mp 12590 2795 13326
intro 13327
dne 13328
mp 12585 2795 2795
intro 13330
intro 13331
mp 12587 13329 13332
intro 13333
dne 13334
spec 12584 1 13335
= 12759 9235
imp 13337 89
all 13338
imp 13339 89
imp 1798 89
imp 13313 1506
imp 12707 13342
imp 12343 89
imp 13318 1506
imp 13344 13345
all 13346
spec 1858 127 2795
spec 13347 1 13348
spec 13343 271 13349
mp 13341 13350 2795
mp 13286 2795 2795
intro 13352
intro 13353
mp 13289 2795 13354
intro 13355
dne 13356
subst 13197 5 575 3766 13357
mp 13340 13351 13358
mp 5929 13336 13359
= 12759 10015
imp 13361 89
all 13362
imp 13363 89
spec 13343 345 13349
mp 13341 13365 2795
mp 13279 2795 2795
intro 13367
intro 13368
mp 13282 13295 13369
intro 13370
dne 13371
subst 13273 5 575 3766 13372
mp 13364 13366 13373
mp 1871 13360 13374
mp 665 13323 13375
subst 13309 575 5 2795 13376
mp 13257 13305 13377
mp 13253 2795 13378
intro 13379
gen 13380
mp 1704 13249 13381
intro 13382
dne 13383
mp 13214 2795 13384
intro 13385
gen 13386
mp 13192 13210 13387
intro 13388
dne 13389
mp 1893 2795 13390
intro 13391
= 1 1399
= 1244 0
spec 49 17 2795
subst 13394 0 5 3753 13395
refl 3508
law 13397
subst 13393 3508 0 13396 13398
spec 102 1 2795
subst 1506 0 3508 13399 13400
mp 1893 2795 13401
intro 13402
mp 2399 13392 13403
intro 13404
dne 13405
intro 13406
intro 13407
intro 13408
gen 13409
gen 13410
gen 13411
gen 13412
gen 13413
mp 1901 13165 13414
intro 13415
= 142 208
imp 13417 89
all 13418
spec 213 127 2795
mp 13341 13420 2795
* 1536 5
* 1461 17
= 13423 1
subst 13424 161 1397 9289 2795
= 1 13423
* 6019 5
* 9631 17
= 13428 1
* 127 5902
* 142 1881
= 13431 1
spec 5249 142 5255
subst 12519 12510 13430 13433 12515
subst 13432 12510 12520 12522 13434
subst 13432 12520 12518 12521 13435
* 127 1101
* 142 3671
= 13438 1103
refl 13437
law 13440
subst 13439 1101 5902 12541 13441
* 9631 1
* 142 348
= 13443 13444
spec 5253 142 5254
spec 13445 5 13446
subst 13429 13437 13430 13442 13447
subst 13429 13430 12518 13436 13448
= 13423 3519
refl 13422
law 13451
subst 13450 1536 6019 10297 13452
subst 13424 13427 12518 13449 13453
subst 13426 13422 12518 13454 13452
subst 12512 12518 13422 13455 12523
subst 12512 13422 1397 13425 13456
subst 5205 142 208 2795 13457
mp 5190 5203 13458
mp 5188 2795 13459
intro 13460
gen 13461
mp 13419 13421 13462
intro 13463
dne 13464
mp 1503 5133 13465
intro 13466
mp 579 2795 13467
intro 13468
gen 13469
mp 1848 2795 13470
intro 13471
dne 13472
intro 13473
intro 13474
gen 13475
gen 13476
gen 13477
mp 1859 13416 13478
intro 13479
= 9541 161
imp 13481 89
all 13482
imp 13483 89
spec 13482 1 2795
= 13422 1
* 127 70
* 142 163
= 13488 1103
refl 13487
law 13490
subst 13489 70 5 2795 13491
* 1 1399
= 1 13488
= 13488 1
* 127 3519
* 142 5230
= 13497 1
* 1 646
= 12528 59
refl 13499
law 13501
subst 13500 646 1399 12298 13502
* 1244 17
* 5902 1
* 5 1103
= 13505 13506
spec 85 127 3512
spec 13507 17 13508
* 575 17
= 12542 1244
spec 5241 1 5242
refl 13510
law 13513
subst 13511 575 1244 13512 13514
= 1 12542
spec 5253 1 5254
spec 12761 17 13517
subst 13516 13510 13496 13518 13514
subst 13498 13510 13504 13515 13519
subst 13498 13504 13499 13509 13520
subst 13498 13499 13493 13503 13521
subst 13489 70 3519 10318 13491
subst 13495 13496 13493 13522 13523
subst 13494 13487 13493 13524 13491
* 1399 1
= 13427 1
* 17 1244
= 13430 1
* 3519 127
* 5230 1
* 5 575
= 13531 13532
spec 85 17 3512
spec 13533 127 13534
* 70 127
= 12510 5240
refl 13536
law 13538
subst 13537 70 3519 10318 13539
= 1 12510
spec 12762 1 12763
spec 3529 127 13542
subst 13541 13536 13528 13543 13539
subst 13529 13536 13530 13540 13544
subst 13529 13530 13493 13535 13545
* 17 575
= 13437 575
refl 13547
law 13549
subst 13548 575 1244 13512 13550
* 6019 1
* 127 1103
= 13552 13553
spec 12762 127 12763
spec 13554 1 13555
subst 13527 13547 13528 13551 13556
subst 13527 13528 13493 13546 13557
= 13422 64
refl 1845
law 13560
subst 13559 646 1399 12298 13561
subst 13486 13526 13493 13558 13562
subst 13486 13493 13487 13525 13563
subst 13486 13487 163 13492 13564
mp 1846 13485 13565
intro 13566
mp 13484 2795 13567
intro 13568
gen 13569
mp 1505 2795 13570
intro 13571
dne 13572
intro 13573
gen 13574
gen 13575
gen 13576
mp 1853 13480 13577
intro 13578
imp 4918 89
= 12760 17
spec 4917 59 2795
* 345 69
= 13583 1
* 3671 5
= 13585 1
= 13585 64
refl 12759
law 13588
subst 13587 1101 127 2795 13589
subst 13586 575 17 2795 13590
= 1 13585
spec 12992 1 12997
subst 13592 12759 12760 13593 13589
subst 13584 12759 17 13591 13594
mp 13581 13582 13595
intro 13596
mp 13580 2795 13597
intro 13598
gen 13599
mp 578 2795 13600
intro 13601
dne 13602
mp 10388 2795 13603
intro 13604
gen 13605
mp 578 2795 13606
intro 13607
dne 13608
intro 13609
intro 13610
gen 13611
gen 13612
gen 13613
mp 1844 13579 13614
intro 13615
imp 665 1676
all 13617
imp 13618 89
imp 602 13619
imp 13620 89
imp 13621 89
imp 786 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 7036 13627
= 25 142
imp 13629 89
all 13630
imp 13631 89
imp 13632 1833
all 13633
spec 1836 5 2795
spec 13634 5 13635
spec 13628 1 13636
mp 6932 13637 6974
gen 13638
gen 13639
mp 1839 13616 13640
intro 13641
= 25 315
imp 13643 89
all 13644
imp 13645 89
imp 13646 1833
all 13647
all 13648
imp 1836 13649
all 13650
= 25 0
imp 13652 89
all 13653
imp 13654 89
imp 13655 1833
all 13656
all 13657
ind 1836
imp 709 1628
all 13660
imp 13661 89
imp 92 13662
imp 13663 89
imp 13664 89
imp 602 13665
imp 13666 89
spec 1831 1 2795
imp 6849 89
all 13669
imp 13670 89
imp 709 709
imp 602 13672
all 13673
imp 13674 89
imp 13671 13675
imp 13676 89
imp 13677 89
imp 1506 13678
imp 13679 89
spec 1626 5 2795
mp 13655 13681 2795
subst 1657 5 0 13682 3752
spec 1636 1 2795
subst 13680 0 5 13683 13684
mp 13667 13668 13685
intro 13686
intro 13687
gen 13688
gen 13689
mp 13658 13659 13690
imp 1564 2378
= 1640 17
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 512 13697
imp 13698 89
imp 782 13699
imp 13700 89
imp 13692 13701
imp 13702 89
imp 13703 89
all 13704
spec 1674 1 2795
spec 1673 5 13706
imp 1824 89
all 13708
imp 13709 89
imp 1756 89
all 13711
= 25 345
imp 13713 89
all 13714
imp 13715 89
imp 13716 1833
imp 4048 1833
all 13718
spec 13719 1 2795
spec 13717 17 13720
= 7 317
imp 13722 89
all 13723
imp 13724 89
spec 247 1 2795
spec 246 127 13726
= 128 317
imp 13728 89
all 13729
imp 13730 89
imp 920 201
imp 1804 13732
spec 2938 17 2939
spec 13733 315 13734
mp 13700 2795 2795
intro 13736
intro 13737
mp 13702 2795 13738
intro 13739
dne 13740
imp 6831 89
= 2 127
imp 13743 89
all 13744
imp 13745 89
spec 3742 17 3743
spec 112 17 2795
mp 13746 13747 13748
subst 206 0 17 2795 3771
mp 1564 2795 13750
intro 13751
mp 13742 13749 13752
mp 782 13741 13753
mp 512 2795 2795
intro 13755
intro 13756
mp 13698 13754 13757
intro 13758
dne 13759
mp 512 13735 13760
mp 13731 13761 2795
mp 13725 13727 13762
mp 661 13721 13763
imp 1871 1740
all 13765
imp 13766 89
imp 786 13767
imp 13768 89
imp 13769 89
imp 665 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
spec 13773 1 2795
= 17 127
imp 12319 13777
+ 348 127
= 13779 142
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 1535 13784
imp 13785 89
imp 12324 13786
imp 13787 89
imp 13778 13788
imp 13789 89
imp 1871 602
imp 786 13791
all 13792
imp 13793 89
imp 665 13794
imp 13795 89
imp 13796 89
imp 709 13797
imp 13798 89
imp 13799 13772
imp 13790 13800
= 5 142
imp 12343 13802
+ 396 17
= 13804 345
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 275 13809
imp 13810 89
imp 12348 13811
imp 13812 89
imp 13803 13813
imp 13814 89
imp 5929 602
imp 709 13816
all 13817
imp 13818 89
imp 1871 13819
imp 13820 89
imp 13821 89
imp 602 13822
imp 13823 89
imp 5929 13791
all 13825
imp 13826 89
imp 665 13827
imp 13828 89
imp 13829 89
imp 1871 13830
imp 13831 89
imp 13824 13832
imp 13815 13833
all 13834
imp 12893 1799
+ 448 17
= 13837 127
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 1213 13842
imp 13843 89
imp 12898 13844
imp 13845 89
imp 13836 13846
imp 13847 89
imp 12582 602
imp 709 13849
all 13850
imp 13851 89
imp 5929 13852
imp 13853 89
imp 13854 89
imp 602 13855
imp 13856 89
imp 12582 1685
all 13858
imp 13859 89
imp 709 13860
imp 13861 89
imp 13862 89
imp 5929 13863
imp 13864 89
imp 13857 13865
imp 13848 13866
all 13867
all 13868
spec 1829 127 2795
spec 13869 17 13870
spec 13835 5 13871
spec 13801 1 13872
mp 1816 13873 2795
mp 1756 13874 2795
mp 1824 13776 13875
intro 13876
mp 13775 2795 13877
intro 13878
gen 13879
mp 13712 13764 13880
intro 13881
dne 13882
mp 13710 2795 13883
intro 13884
gen 13885
mp 13705 13707 13886
intro 13887
dne 13888
mp 1833 2795 13889
intro 13890
subst 13680 0 5 3753 13684
mp 13667 13668 13892
intro 13893
mp 1833 2795 13894
intro 13895
mp 2399 13891 13896
intro 13897
dne 13898
intro 13899
gen 13900
gen 13901
intro 13902
gen 13903
mp 13651 13691 13904
mp 1837 13642 13905
intro 13906
imp 665 13791
all 13908
imp 13909 89
imp 665 13910
imp 13911 89
imp 13912 89
imp 786 13913
imp 13914 89
imp 13915 13772
imp 1871 1676
all 13917
imp 13918 89
imp 602 13919
imp 13920 89
imp 13921 89
imp 665 13922
imp 13923 89
imp 709 13791
all 13925
imp 13926 89
imp 665 13927
imp 13928 89
imp 13929 89
imp 602 13930
imp 13931 89
imp 13924 13932
all 13933
spec 1696 17 2795
spec 13934 127 13935
spec 13916 1 13936
+ 142 348
= 1079 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
+ 142 394
+ 345 396
= 13946 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13799 13915
imp 13954 13955
+ 345 446
+ 127 448
= 13957 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 665 13816
all 13966
imp 13967 89
imp 1871 13968
imp 13969 89
imp 13970 89
imp 786 13971
imp 13972 89
imp 13973 13824
imp 13965 13974
all 13975
+ 127 2201
= 10649 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 786 13849
all 13985
imp 13986 89
imp 5929 13987
imp 13988 89
imp 13989 89
imp 709 13990
imp 13991 89
imp 13992 13857
imp 13984 13993
all 13994
all 13995
spec 1761 127 2795
spec 13996 5 13997
spec 13976 17 13998
spec 13956 1 13999
imp 12319 1638
+ 348 5
= 14002 142
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 1545 14007
imp 14008 89
imp 12324 14009
imp 14010 89
imp 14001 14011
imp 14012 89
= 395 13947
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14013 14020
imp 1565 3719
= 1659 345
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 414 14027
imp 14028 89
imp 566 14029
imp 14030 89
imp 14022 14031
imp 14032 89
+ 271 575
= 1386 14034
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14033 14041
all 14042
spec 1796 17 2795
spec 14043 127 14044
spec 14021 5 14045
mp 1816 14046 2795
mp 13945 14000 14047
mp 1756 14048 2795
mp 1748 13937 14049
intro 14050
intro 14051
gen 14052
gen 14053
gen 14054
gen 14055
mp 1830 13907 14056
intro 14057
imp 1595 89
all 14059
= 513 345
imp 14061 89
imp 512 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 566 14067
imp 14068 89
imp 1763 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
spec 1771 17 2795
spec 14074 5 14075
+ 345 1103
= 1102 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
spec 14082 1 2795
+ 5 70
+ 127 8423
= 14086 14087
spec 1788 0 2795
= 1386 1
+ 163 17
= 14091 1
+ 142 9150
= 1 14093
= 14093 1
= 14093 143
refl 14087
law 14097
subst 14096 8423 0 8425 14098
subst 14095 7686 127 7692 14099
subst 14094 14087 127 14100 14098
imp 1564 4283
+ 575 17
= 14103 142
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 1004 14108
imp 14109 89
imp 782 14110
imp 14111 89
imp 14102 14112
imp 14113 89
imp 1798 1565
= 162 345
imp 14116 89
imp 1545 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 657 14122
imp 14123 89
imp 14115 14124
imp 14125 89
imp 1798 3719
+ 1103 5
= 14128 345
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 1570 14133
imp 14134 89
imp 657 14135
imp 14136 89
imp 14127 14137
imp 14138 89
imp 14139 1585
imp 14126 14140
imp 12319 1565
= 6954 271
imp 14143 89
imp 12328 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 12324 14149
imp 14150 89
imp 14142 14151
imp 14152 89
imp 12319 2707
= 14002 271
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 1545 14159
imp 14160 89
imp 12324 14161
imp 14162 89
imp 14154 14163
imp 14164 89
imp 14165 1547
imp 14153 14166
all 14167
= 1571 291
imp 14169 89
imp 1570 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 782 14175
imp 14176 89
imp 1566 14177
imp 14178 89
imp 1564 5930
= 1640 291
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 512 14185
imp 14186 89
imp 782 14187
imp 14188 89
imp 14180 14189
imp 14190 89
= 513 271
imp 14191 14192
imp 14179 14193
all 14194
all 14195
spec 1784 127 2795
spec 14196 17 14197
spec 14168 1 14198
spec 14141 5 14199
mp 1595 14200 2795
mp 14114 14201 2795
subst 14092 127 14087 14101 14202
+ 3519 5
= 1 14091
= 14091 42
refl 1659
law 14207
subst 14206 70 3519 10318 14208
subst 14205 1659 14204 14209 14208
+ 5 3519
= 25 42
spec 15 5 2795
spec 14212 3519 14213
= 1386 25
refl 14086
law 14216
subst 14215 70 3519 10318 14217
subst 14090 14211 14204 14214 14218
subst 14090 14204 1659 14210 14219
subst 14090 1659 14087 14203 14220
mp 14088 14089 14221
intro 14222
mp 1790 14085 14223
intro 14224
mp 14084 2795 14225
intro 14226
gen 14227
mp 14060 14076 14228
intro 14229
dne 14230
intro 14231
gen 14232
gen 14233
gen 14234
mp 1797 14058 14235
intro 14236
= 6902 345
imp 14238 89
imp 1545 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 657 14244
imp 14245 89
imp 12299 14246
imp 14247 89
imp 14139 1575
imp 14248 14249
imp 657 14250
imp 14165 1550
imp 14153 14252
imp 12324 14253
all 14254
imp 14192 89
imp 512 14256
imp 14257 89
imp 14191 14258
imp 14179 14259
imp 782 14260
all 14261
all 14262
spec 1778 127 2795
spec 14263 17 14264
spec 14255 5 14265
spec 14251 1 14266
mp 782 14267 13753
mp 1582 14268 2795
mp 1651 14269 2795
mp 514 2795 2795
intro 14271
intro 14272
mp 516 14270 14273
intro 14274
dne 14275
mp 514 2795 14276
intro 14277
= 734 1
mp 1639 2795 2795
intro 14280
intro 14281
mp 1650 2795 14282
intro 14283
dne 14284
mp 1564 14285 2795
spec 3 1 2795
= 734 13
spec 49 5 2795
= 646 3519
subst 14290 17 0 2795 6060
subst 6978 1912 0 14289 14291
refl 513
law 14293
subst 14288 69 0 14292 14294
subst 14279 2 1 14287 14295
subst 14279 1 127 14286 14296
mp 514 2795 14297
intro 14298
mp 1854 14278 14299
intro 14300
dne 14301
intro 14302
intro 14303
gen 14304
gen 14305
gen 14306
gen 14307
mp 1785 14237 14308
intro 14309
mp 1579 2795 2795
intro 14311
intro 14312
mp 1581 2795 14313
intro 14314
dne 14315
mp 782 14316 2795
= 734 142
imp 14318 89
imp 1804 14319
imp 14320 89
= 1805 345
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 1804 14326
imp 14327 89
imp 1535 14323
imp 14329 89
+ 1461 1
= 14331 271
imp 14332 89
imp 12328 14333
imp 14334 89
imp 1799 89
imp 2634 14336
+ 1536 5
= 14338 345
imp 14339 89
imp 800 14340
imp 14341 89
= 316 271
imp 14343 89
all 14344
imp 14345 89
+ 1461 17
= 14347 271
imp 14348 89
imp 14346 14349
imp 14350 89
= 12329 271
imp 14352 89
imp 12328 14353
imp 14354 89
= 142 5
imp 14356 1553
imp 14357 89
imp 14355 14358
imp 14351 14359
= 848 291
imp 14361 89
all 14362
imp 14363 89
+ 11586 127
= 14365 291
imp 14366 89
imp 14364 14367
imp 14368 89
= 12353 291
imp 14370 89
imp 12352 14371
imp 14372 89
= 345 5
imp 2634 89
imp 14374 14375
imp 14376 89
imp 14373 14377
imp 14369 14378
all 14379
= 316 363
imp 14381 89
all 14382
imp 14383 89
+ 1453 17
= 14385 363
imp 14386 89
imp 14384 14387
imp 14388 89
= 12903 363
imp 14390 89
imp 12902 14391
imp 14392 89
= 271 5
imp 14394 1553
imp 14395 89
imp 14393 14396
imp 14389 14397
all 14398
all 14399
= 316 415
imp 14401 89
all 14402
imp 14403 89
+ 4624 17
= 14405 415
imp 14406 89
imp 14404 14407
imp 14408 89
= 12926 415
imp 14410 89
imp 12925 14411
imp 14412 89
imp 14413 1555
imp 14409 14414
all 14415
all 14416
all 14417
= 1537 2168
imp 14419 89
imp 1535 14420
imp 14421 89
= 1546 2168
imp 14423 89
imp 1545 14424
imp 14425 89
imp 14426 1555
imp 14422 14427
all 14428
all 14429
all 14430
all 14431
spec 1562 345 2795
spec 14432 142 14433
spec 14418 127 14434
spec 14400 5 14435
spec 14380 1 14436
spec 14360 17 14437
mp 14342 14438 2795
mp 14330 14439 2795
mp 1799 2795 2795
intro 14441
intro 14442
mp 14337 14440 14443
intro 14444
dne 14445
subst 14335 5 17 14446 2795
intro 14447
mp 1535 2795 2795
mp 14322 14449 2795
intro 14450
mp 14330 14448 14451
mp 1541 2795 14452
intro 14453
gen 14454
mp 14324 2795 14455
intro 14456
dne 14457
intro 14458
mp 14325 2795 2795
intro 14460
intro 14461
mp 14327 2795 14462
intro 14463
dne 14464
mp 14325 14459 14465
intro 14466
mp 1804 2795 2795
intro 14468
intro 14469
mp 14327 2795 14470
intro 14471
dne 14472
mp 1804 14467 14473
intro 14474
imp 1798 13802
imp 657 14328
imp 14477 89
imp 14476 14478
mp 14477 2795 2795
intro 14480
intro 14481
mp 14479 2795 14482
intro 14483
dne 14484
mp 657 14485 2795
mp 14328 14475 14486
intro 14487
mp 1572 2795 2795
intro 14489
intro 14490
mp 1574 2795 14491
intro 14492
dne 14493
mp 1572 14488 14494
intro 14495
mp 1570 2795 2795
intro 14497
intro 14498
mp 1574 2795 14499
intro 14500
dne 14501
mp 1570 14496 14502
intro 14503
mp 1575 14504 2795
mp 14321 2795 14505
intro 14506
gen 14507
mp 1577 14317 14508
intro 14509
dne 14510
intro 14511
intro 14512
intro 14513
gen 14514
gen 14515
gen 14516
gen 14517
mp 1779 14310 14518
intro 14519
= 513 142
imp 14521 89
imp 512 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 253 14530
spec 525 5 2795
spec 14531 1 14532
mp 253 14533 6161
imp 14060 89
imp 1798 206
imp 1550 89
all 14537
imp 14538 89
imp 657 14539
imp 14540 89
imp 14536 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
spec 14544 5 2795
imp 1575 14248
imp 1550 14153
all 14549
imp 14258 14179
all 14551
all 14552
spec 1605 127 2795
spec 14553 17 14554
spec 14550 5 14555
spec 14548 1 14556
mp 517 14557 2795
mp 1582 14547 14558
intro 14559
mp 14546 2795 14560
intro 14561
gen 14562
mp 519 2795 14563
intro 14564
dne 14565
mp 14535 2795 14566
intro 14567
gen 14568
mp 522 14534 14569
intro 14570
dne 14571
mp 1770 2795 14572
intro 14573
imp 206 1902
* 5 0
+ 14576 1
= 14577 17
imp 14578 89
imp 414 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 253 14584
imp 14585 89
imp 14575 14586
imp 14587 89
spec 1768 0 2795
intro 3771
mp 14575 2795 14590
spec 3747 1 3748
mp 253 14592 2795
mp 3739 14593 3759
intro 14594
dne 14595
intro 14596
mp 14585 14591 14597
intro 14598
mp 14588 14589 14599
intro 14600
mp 1770 2795 14601
intro 14602
mp 207 14574 14603
intro 14604
dne 14605
gen 14606
gen 14607
mp 1772 14520 14608
intro 14609
+ 127 69
+ 0 70
= 14611 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
spec 1725 1 2795
spec 1724 5 14620
+ 142 69
= 14622 14612
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
+ 142 70
= 14611 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
+ 142 163
+ 345 575
= 14638 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
+ 345 163
= 14647 1387
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
= 14638 1387
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14654 14661
imp 14646 14662
+ 345 1101
= 14664 1113
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
= 14664 1104
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 1111 14678
imp 14671 14679
all 14680
spec 1099 1 2795
spec 1098 5 14682
spec 14681 17 14683
spec 14663 0 14684
+ 127 70
= 14622 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
= 1386 14639
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14654 14700
spec 1123 1 2795
spec 1122 17 14702
spec 14701 5 14703
= 1413 1423
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 14654
imp 12099 14712
= 575 271
imp 14714 89
all 14715
imp 14716 89
+ 17 448
= 10641 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 1111
imp 14717 14726
all 14727
spec 1735 1 2795
spec 1734 127 14729
spec 14728 17 14730
spec 14713 5 14731
mp 1745 2795 2795
intro 14733
intro 14734
mp 1747 2795 14735
intro 14736
dne 14737
mp 786 2795 2795
intro 14739
intro 14740
mp 1744 14738 14741
intro 14742
dne 14743
mp 786 14732 14744
mp 1078 14745 2795
mp 14693 14704 14746
mp 14637 14685 14747
spec 1738 1 2795
spec 1737 17 14749
mp 1747 2795 5734
intro 14751
dne 14752
mp 709 14750 14753
mp 14629 14748 14754
mp 14619 14621 14755
mp 602 2795 14756
mp 786 2795 14744
imp 1871 709
imp 665 14759
all 14760
imp 14761 89
imp 12099 14762
imp 14763 89
imp 14764 89
imp 1931 14765
mp 14764 2795 2795
intro 14767
intro 14768
mp 14766 2795 14769
intro 14770
dne 14771
mp 14761 2795 2795
intro 14773
intro 14774
mp 14763 14772 14775
intro 14776
dne 14777
spec 14760 1 14778
+ 345 69
= 14780 14612
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
spec 1724 127 14620
= 14780 14630
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
+ 271 163
= 14796 14639
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
= 14796 1387
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14654 14810
imp 14803 14811
+ 291 1101
= 14813 1113
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
= 14813 1104
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 1111 14827
imp 14820 14828
all 14829
spec 1098 127 14682
spec 14830 17 14831
spec 14812 0 14832
+ 345 70
= 14622 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
spec 14701 127 14703
= 13957 14718
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 14654
imp 4960 14850
imp 10664 1111
imp 4966 14852
all 14853
spec 1734 142 14729
spec 14854 17 14855
spec 14851 127 14856
mp 665 14857 2795
+ 271 446
= 14859 14718
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
+ 271 448
= 447 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14866 14874
= 2200 13977
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 10664 14882
all 14883
spec 1123 142 2795
spec 14884 127 14885
spec 14875 17 14886
mp 1421 14887 2795
mp 13954 14858 14888
mp 14841 14842 14889
mp 14795 14833 14890
mp 709 14750 2795
mp 14629 14891 14892
mp 14787 14788 14893
mp 786 14779 14894
mp 665 14895 2795
intro 14896
intro 14897
gen 14898
mp 1750 14758 14899
intro 14900
mp 1753 14757 14901
intro 14902
intro 14903
intro 14904
gen 14905
gen 14906
gen 14907
gen 14908
mp 1762 14610 14909
intro 14910
+ 0 1103
= 1102 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
+ 17 9150
= 14920 1716
imp 14921 89
all 14922
imp 14923 89
spec 14917 0 2795
+ 5 8423
= 14926 14612
spec 14922 1 2795
= 14920 1
+ 0 163
= 1 14930
= 14930 1
+ 0 3519
spec 3 3519 2795
= 14930 2
refl 14612
law 14936
subst 14935 70 3519 10318 14937
subst 14932 14933 3519 14934 14938
subst 14931 14612 3519 14939 14937
subst 8416 3519 14612 14940 10318
subst 1552 70 14612 14941 8432
add0 5
law 14943
= 14920 25
refl 14926
law 14946
subst 14945 8423 0 8425 14947
subst 14929 7358 5 14944 14948
subst 14929 5 14612 14942 14949
mp 14927 14928 14950
intro 14951
mp 14924 14925 14952
intro 14953
mp 14919 2795 14954
intro 14955
gen 14956
mp 1505 2795 14957
intro 14958
dne 14959
intro 14960
gen 14961
gen 14962
mp 1739 14911 14963
intro 14964
+ 127 396
= 13946 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
+ 142 448
= 13957 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
+ 271 2199
+ 345 2201
= 14982 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
* 291 646
+ 345 14991
= 14992 14974
imp 14993 89
all 14994
imp 14995 89
spec 14988 69 2795
* 271 69
+ 142 14998
+ 127 12449
= 14999 15000
spec 14994 70 2795
= 14992 1
* 7063 5
+ 142 15004
* 4583 17
+ 345 15006
= 15007 1
+ 345 7063
= 15009 1
= 13946 1
+ 127 12290
* 4583 5
+ 142 15013
= 15014 1
* 1 12436
+ 15016 127
* 291 163
+ 142 15018
= 1 15019
= 15019 1
+ 127 15016
spec 7680 15016 7681
= 15019 143
= 15018 1
* 271 3519
* 291 5230
= 15027 1
* 1 7063
* 5 4583
= 15030 59
spec 3540 17 3541
refl 15029
law 15033
subst 15031 7063 12436 15032 15034
* 3503 17
spec 3569 17 3570
* 396 17
* 446 127
= 15039 1244
refl 15038
law 15041
subst 15040 396 3503 3542 15042
= 1 15039
spec 3581 17 3587
subst 15044 15038 15026 15045 15042
subst 15028 15038 15036 15043 15046
subst 15028 15036 15029 15037 15047
subst 15028 15029 15016 15035 15048
= 15018 448
refl 12449
law 15051
subst 15050 70 3519 10318 15052
subst 15025 15026 15016 15049 15053
refl 15000
law 15055
subst 15024 12449 15016 15054 15056
subst 15021 15022 15017 15023 15057
subst 15020 15000 15017 15058 15056
= 15014 143
= 15013 1
* 127 291
* 15062 5
= 15063 1
* 17 3503
* 127 292
= 15066 1
* 3519 271
spec 13533 271 13534
* 70 271
* 163 291
= 15071 3517
refl 15070
law 15073
subst 15072 70 3519 10318 15074
= 1 15071
spec 3529 271 13542
subst 15076 15070 15065 15077 15074
subst 15067 15070 15068 15075 15078
subst 15067 15068 15016 15069 15079
* 127 446
= 15081 575
refl 12438
law 15083
subst 15082 396 3503 3542 15084
* 15062 1
* 127 448
= 15086 15087
spec 12762 271 12763
spec 15088 1 15089
subst 15064 12438 15065 15085 15090
subst 15064 15065 15016 15080 15091
= 15013 64
refl 12290
law 15094
subst 15093 7063 12436 15032 15095
subst 15061 12437 15016 15092 15096
refl 15012
law 15098
subst 15060 12290 15016 15097 15099
subst 15015 15022 15017 15023 15100
subst 15015 15017 15000 15059 15101
+ 142 64
= 13946 15103
= 1 4583
refl 7063
law 15106
subst 15105 7063 345 2795 15107
refl 1071
law 15109
subst 15104 345 7063 15108 15110
subst 15011 15012 15000 15102 15111
subst 15010 1071 15000 15112 2795
+ 345 3519
= 15007 15114
refl 15005
law 15116
subst 15115 7063 345 2795 15117
subst 15008 1070 15000 15113 15118
* 5 12436
+ 15120 142
= 1 15007
+ 142 15120
spec 9276 15120 9277
= 15007 4146
= 15006 1
* 12436 5
* 15062 17
= 15128 1
* 17 1139
* 127 3328
= 15131 1
* 3508 271
= 13526 13547
spec 3530 17 3531
spec 15134 271 15135
* 69 271
* 646 291
= 15138 3517
refl 15137
law 15140
subst 15139 69 3508 6053 15141
= 1 15138
= 1845 13487
spec 12762 5 12763
spec 15144 271 15145
subst 15143 15137 15130 15146 15141
subst 15132 15137 15133 15142 15147
subst 15132 15133 15120 15136 15148
* 17 394
* 127 3559
= 15151 575
refl 15150
law 15153
subst 15152 394 1139 3562 15154
spec 15088 5 15089
subst 15129 15150 15130 15155 15156
subst 15129 15130 15120 15149 15157
= 15006 3519
refl 15004
law 15160
subst 15159 7063 12436 15032 15161
subst 15126 15127 15120 15158 15162
subst 15125 15004 15120 15163 15117
subst 15008 15123 15121 15124 15164
subst 15122 15005 15121 15165 15117
= 14992 4146
= 14991 1
* 271 3508
* 291 1399
= 15170 1
* 5 7063
* 17 4583
= 15173 70
refl 15172
law 15175
subst 15174 7063 12436 15032 15176
* 1139 17
spec 3547 17 3548
* 394 17
* 3559 127
= 15181 1244
refl 15180
law 15183
subst 15182 394 1139 3562 15184
= 1 15181
spec 12845 17 12846
subst 15186 15180 15169 15187 15184
subst 15171 15180 15178 15185 15188
subst 15171 15178 15172 15179 15189
subst 15171 15172 15120 15177 15190
= 14991 448
refl 14998
law 15193
subst 15192 69 3508 6053 15194
subst 15168 15169 15120 15191 15195
refl 14999
law 15197
subst 15167 14998 15120 15196 15198
subst 15003 15123 15121 15124 15199
subst 15003 15121 15005 15166 15200
subst 15003 15005 15000 15119 15201
mp 15001 15002 15202
intro 15203
mp 14996 14997 15204
intro 15205
mp 14990 2795 15206
intro 15207
gen 15208
mp 1074 2795 15209
intro 15210
dne 15211
mp 14981 2795 15212
intro 15213
gen 15214
mp 1077 2795 15215
intro 15216
dne 15217
mp 14973 2795 15218
intro 15219
gen 15220
mp 1729 2795 15221
intro 15222
dne 15223
intro 15224
intro 15225
gen 15226
gen 15227
gen 15228
gen 15229
mp 1736 14965 15230
intro 15231
+ 127 161
= 1103 15233
imp 15234 89
all 15235
imp 15236 89
= 1103 161
imp 15238 89
all 15239
imp 15240 89
+ 142 5
= 348 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 5901
imp 1963 15247
= 396 18
imp 15249 89
all 15250
imp 15251 89
imp 15252 5925
imp 2829 15253
all 15254
spec 1714 127 2795
spec 15255 17 15256
spec 15248 163 15257
= 163 163
spec 15239 5 2795
refl 163
law 15261
mp 15259 15260 15262
intro 15263
mp 15241 15258 15264
= 575 1386
spec 15235 1 2795
= 1 15233
refl 1386
law 15269
subst 15268 1386 1716 2795 15270
+ 0 1101
= 1 15272
= 15272 1
+ 0 1244
spec 3 1244 2795
= 15272 2
refl 1716
law 15278
subst 15277 575 1244 13512 15279
subst 15274 15275 1244 15276 15280
subst 15273 1716 1244 15281 15279
subst 4496 1244 1716 15282 13512
subst 4496 1716 1386 15271 15283
mp 15266 15267 15284
intro 15285
mp 15237 15265 15286
mp 1730 2795 15287
intro 15288
gen 15289
mp 1719 2795 15290
intro 15291
dne 15292
mp 579 2795 15293
intro 15294
gen 15295
mp 1722 2795 15296
intro 15297
dne 15298
intro 15299
gen 15300
gen 15301
mp 1726 15232 15302
intro 15303
+ 5 17
= 575 15305
imp 15306 89
all 15307
imp 15308 89
= 1103 18
imp 15310 89
all 15311
imp 15312 89
imp 15313 1959
imp 10388 15314
= 348 18
imp 15316 89
all 15317
imp 15318 89
imp 15319 1963
imp 10357 15320
all 15321
spec 1709 17 2795
spec 15322 1 15323
spec 15315 5 15324
mp 1705 15325 2795
spec 14212 1 14213
subst 1959 8 13 15327 2795
mp 15309 15326 15328
intro 15329
intro 15330
gen 15331
gen 15332
gen 15333
mp 1715 15304 15334
intro 15335
+ 127 17
= 1103 15337
imp 15338 89
all 15339
+ 142 127
+ 15341 1
= 15342 142
imp 15343 89
all 15344
imp 15345 89
spec 102 142 2795
subst 2829 0 17 6837 15347
intro 15348
= 128 0
imp 15350 89
all 15351
imp 15352 89
spec 1626 17 2795
+ 127 142
+ 15355 1
+ 0 142
= 15356 15357
imp 15358 89
all 15359
imp 15360 89
+ 15242 1
+ 0 5
= 15362 15363
imp 15364 89
all 15365
imp 15366 89
= 143 0
imp 15368 89
all 15369
imp 15370 89
imp 15367 15371
+ 764 1
= 15373 18
imp 15374 89
all 15375
imp 15376 89
imp 15377 8396
all 15378
spec 181 17 2795
spec 15379 0 15380
spec 15372 127 15381
= 15342 15357
imp 15383 89
all 15384
imp 15385 89
= 15356 15341
imp 15387 89
all 15388
imp 15389 89
+ 142 345
+ 15391 1
= 15392 1346
imp 15393 89
all 15394
imp 15395 89
+ 1346 1
= 15397 5
imp 15398 89
all 15399
imp 15400 89
= 15392 5
imp 15402 89
all 15403
imp 15404 89
imp 15401 15405
imp 15396 15406
+ 0 127
+ 345 271
+ 15409 1
= 15410 17
imp 15411 89
all 15412
imp 15413 89
= 15410 5
imp 15415 89
all 15416
imp 15417 89
imp 123 15418
imp 15414 15419
all 15420
+ 17 127
spec 140 15422 2795
spec 15421 15337 15423
spec 15407 15408 15424
= 15422 15337
= 15355 1
imp 15427 15405
spec 125 15422 2795
spec 15428 15337 15429
= 1 15341
spec 7680 17 7681
refl 15337
law 15433
subst 15431 15337 15422 15432 15434
mp 15426 15430 15435
mp 15390 15425 15436
= 143 15357
imp 15438 89
all 15439
imp 15440 89
= 15397 345
imp 15442 89
all 15443
imp 15444 89
imp 8400 15401
imp 15445 15446
+ 271 345
+ 15448 1
= 15449 17
imp 15450 89
all 15451
imp 15452 89
= 15449 5
imp 15454 89
all 15455
imp 15456 89
imp 123 15457
imp 15453 15458
all 15459
spec 140 15337 2795
spec 15460 127 15461
spec 15447 15408 15462
mp 15346 15463 2795
= 127 15408
imp 4907 8400
spec 125 127 2795
spec 15466 15408 15467
= 1 15357
spec 3 127 2795
refl 15408
law 15471
subst 15469 15408 127 15470 15472
mp 15465 15468 15473
mp 15441 15464 15474
mp 15386 15437 15475
mp 15361 15382 15476
mp 15353 15354 15477
mp 1564 15349 15478
intro 15479
= 12329 142
imp 15481 89
all 15482
imp 15483 89
= 15342 346
imp 15485 89
all 15486
imp 15487 89
= 15397 7063
imp 15489 89
all 15490
imp 15491 89
= 7064 5
imp 15493 89
all 15494
imp 15495 89
imp 15496 15401
imp 15492 15497
spec 15460 1103 15461
spec 15498 127 15499
= 15337 1103
= 15341 1
imp 15502 15401
spec 125 15337 2795
spec 15503 1103 15504
= 1 346
refl 1103
law 15507
subst 15506 1103 15337 2795 15508
mp 15501 15505 15509
mp 15488 15500 15510
= 6954 142
imp 15512 89
all 15513
imp 15514 89
= 12329 3671
imp 15516 89
all 15517
imp 15518 89
= 7064 3493
imp 15520 89
all 15521
imp 15522 89
+ 3493 1
= 15524 5
imp 15525 89
all 15526
imp 15527 89
imp 15528 15496
imp 15523 15529
+ 4583 1
= 15531 17
imp 15532 89
all 15533
imp 15534 89
= 15531 5
imp 15536 89
all 15537
imp 15538 89
imp 123 15539
imp 15535 15540
all 15541
spec 140 1103 2795
spec 15542 1101 15543
spec 15530 127 15544
= 7058 271
imp 15546 89
all 15547
imp 15548 89
= 7064 394
imp 15550 89
all 15551
imp 15552 89
imp 123 15553
imp 15549 15554
+ 291 1
= 15556 291
imp 15557 89
all 15558
imp 15559 89
+ 3559 1
= 15561 446
imp 15562 89
all 15563
imp 15564 89
imp 123 15565
imp 15560 15566
all 15567
+ 363 1
= 15569 127
imp 15570 89
all 15571
imp 15572 89
+ 12807 1
= 15574 163
imp 15575 89
all 15576
imp 15577 89
imp 123 15578
imp 15573 15579
all 15580
all 15581
spec 172 142 2795
spec 15582 142 15583
spec 15568 1 15584
spec 15555 5 15585
spec 107 142 2795
mp 7050 15586 15587
imp 606 598
spec 221 5 2795
spec 15589 1 15590
mp 215 15591 2795
mp 219 15588 15592
mp 15519 15545 15593
= 3671 1
imp 15595 15528
spec 125 1101 2795
spec 15596 127 15597
mp 12710 15598 2795
mp 15515 15594 15599
mp 15484 15511 15600
mp 15346 15480 15601
mp 13580 2795 15602
intro 15603
= 396 142
imp 15605 89
all 15606
imp 15607 89
spec 15606 1 2795
= 13938 15341
+ 1 394
= 15611 7679
= 394 142
imp 15612 15613
+ 1 3559
= 15615 13
= 3559 5
imp 15616 15617
all 15618
spec 46 348 2795
spec 15619 127 15620
spec 15614 142 15621
= 1413 1
+ 3671 348
+ 3493 394
= 15625 1
* 345 25
* 271 150
= 15628 1
= 15628 396
refl 15627
law 15631
subst 15630 25 5 2795 15632
subst 15629 346 15341 2795 15633
= 1 15628
* 271 128
+ 3493 396
= 15636 15637
* 291 8
+ 446 448
= 15639 15640
all 15641
spec 74 345 2795
spec 15642 17 15643
spec 15638 1 15644
subst 15635 15627 15624 15645 15632
subst 15626 15627 15341 15634 15646
= 1413 15611
= 1 3493
refl 3671
law 15650
subst 15649 3671 142 2795 15651
refl 13938
law 15653
subst 15648 142 3671 15652 15654
subst 15623 15624 15341 15647 15655
mp 15610 15622 15656
mp 4916 15609 15657
intro 15658
mp 15608 2795 15659
intro 15660
gen 15661
mp 122 2795 15662
intro 15663
dne 15664
mp 13580 2795 15665
intro 15666
mp 215 15604 15667
intro 15668
dne 15669
mp 13580 2795 15670
intro 15671
gen 15672
mp 15340 2795 15673
intro 15674
dne 15675
mp 10388 2795 15676
intro 15677
gen 15678
mp 578 2795 15679
intro 15680
dne 15681
intro 15682
intro 15683
gen 15684
gen 15685
gen 15686
mp 1710 15336 15687
intro 15688
mp 1681 2795 2795
intro 15690
intro 15691
mp 1683 2795 15692
intro 15693
dne 15694
mp 1680 15695 6199
intro 15696
dne 15697
mp 602 2795 15698
mp 1683 2795 5734
intro 15700
dne 15701
mp 709 2795 15702
mp 1938 2795 2795
intro 15704
intro 15705
mp 1940 12262 15706
intro 15707
dne 15708
spec 1937 1 15709
mp 786 15710 2795
mp 709 15711 2795
intro 15712
intro 15713
gen 15714
mp 1687 15703 15715
intro 15716
mp 1690 15699 15717
intro 15718
intro 15719
gen 15720
gen 15721
gen 15722
mp 1697 15689 15723
intro 15724
imp 1651 89
all 15726
imp 15727 89
imp 14139 89
all 15729
imp 15730 89
spec 15729 1 2795
imp 1575 14139
imp 1550 14165
all 15734
imp 14258 14191
all 15736
all 15737
spec 1655 127 2795
spec 15738 17 15739
spec 15735 5 15740
spec 15733 1 15741
mp 517 15742 2795
mp 1651 15732 15743
intro 15744
mp 15731 2795 15745
intro 15746
gen 15747
mp 519 2795 15748
intro 15749
dne 15750
mp 15728 2795 15751
intro 15752
gen 15753
mp 522 14534 15754
intro 15755
dne 15756
mp 1673 2795 15757
intro 15758
= 5 5
imp 206 15760
+ 59 17
= 15762 17
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 201 15767
imp 15768 89
imp 253 15769
imp 15770 89
imp 15761 15771
imp 15772 89
spec 1671 5 2795
intro 3752
mp 15761 2795 15775
mp 15770 15776 14597
intro 15777
mp 15773 15774 15778
intro 15779
mp 1673 2795 15780
intro 15781
mp 207 15759 15782
intro 15783
dne 15784
gen 15785
gen 15786
mp 1675 15725 15787
intro 15788
= 249 183
imp 15790 89
all 15791
imp 15792 89
imp 201 253
imp 15793 15794
spec 5158 208 5159
spec 15795 17 15796
imp 112 489
spec 190 0 2795
spec 15798 1 15799
mp 112 15800 2943
mp 489 15797 15801
mp 516 2795 13757
intro 15803
dne 15804
mp 512 15802 15805
mp 782 6832 15806
mp 6831 15807 6837
intro 15808
dne 15809
intro 15810
mp 1639 2795 15811
mp 512 2795 15805
spec 1642 5 2795
mp 516 2795 14273
intro 15815
dne 15816
mp 514 15814 15817
intro 15818
mp 1644 15813 15819
intro 15820
intro 15821
mp 1648 15812 15822
intro 15823
intro 15824
gen 15825
gen 15826
gen 15827
gen 15828
mp 1656 15789 15829
intro 15830
mp 102 2795 13400
mp 92 2795 6257
intro 2795
intro 15834
gen 15835
mp 1630 15833 15836
intro 15837
mp 1633 15832 15838
intro 15839
gen 15840
mp 1637 15831 15841
intro 15842
spec 229 1 2795
spec 228 0 15844
mp 1625 15845 2795
mp 112 15846 2943
intro 15847
gen 15848
mp 1627 15843 15849
intro 15850
= 161 1
= 161 1103
= 1546 127
imp 15854 89
imp 1545 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 657 15860
imp 15861 89
imp 14536 15862
imp 15863 89
= 162 127
imp 15865 89
imp 1545 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 657 15871
imp 15872 89
imp 14115 15873
imp 15874 89
imp 12319 1564
= 7590 142
imp 15877 89
imp 12328 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 12324 15883
imp 15884 89
imp 15876 15885
imp 15886 89
imp 12328 15482
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 12324 15892
imp 15893 89
imp 12320 15894
imp 15895 89
imp 15896 1552
imp 15887 15897
imp 12343 1565
= 7064 345
imp 15900 89
imp 12352 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 12348 15906
imp 15907 89
imp 15899 15908
imp 15909 89
= 12353 345
imp 15911 89
imp 12352 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 12348 15917
imp 15918 89
imp 12344 15919
imp 15920 89
imp 15921 119
imp 15910 15922
all 15923
= 1571 271
imp 15925 89
imp 1570 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 782 15931
imp 15932 89
imp 1566 15933
imp 15934 89
= 1584 271
imp 15936 89
imp 1570 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 782 15942
imp 15943 89
imp 1583 15944
imp 15945 89
imp 15946 119
imp 15935 15947
all 15948
all 15949
spec 1600 17 2795
spec 15950 127 15951
spec 15924 5 15952
spec 15898 1 15953
mp 15875 15954 2795
+ 575 0
= 15956 17
imp 15957 89
imp 657 15958
imp 15959 89
imp 12328 15513
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 12324 15965
imp 15966 89
imp 14142 15967
imp 15968 89
imp 15857 15969
imp 15889 15910
all 15971
imp 14064 15935
all 15973
all 15974
spec 1605 17 2795
spec 15975 127 15976
spec 15972 1 15977
spec 15970 0 15978
= 0 127
imp 15980 89
= 2 142
imp 15982 89
all 15983
imp 15984 89
spec 3742 127 3743
spec 112 127 2795
mp 15985 15986 15987
subst 206 0 127 2795 3771
mp 1798 2795 15989
intro 15990
mp 15981 15988 15991
mp 657 2795 15992
+ 1101 0
= 15994 1
subst 3763 575 1244 13512 3765
+ 1244 0
add0 1244
law 15998
= 15994 6360
refl 15956
law 16001
subst 16000 575 1244 13512 16002
subst 15995 15997 1244 15999 16003
subst 15995 1244 575 15996 16004
subst 15995 575 17 2795 16005
mp 15957 15993 16006
intro 16007
mp 15960 15979 16008
mp 15864 15955 16009
subst 15853 5 1 16010 15262
subst 15852 575 17 2795 16011
mp 5188 2795 16012
intro 16013
* 0 17
= 16015 1
= 1912 1
= 1912 64
subst 3719 127 0 2795 11632
subst 16018 0 127 16019 8364
subst 16017 575 17 2795 16020
subst 8362 48 0 8361 8364
subst 16016 0 48 16022 14289
subst 16016 48 17 16021 16023
= 161 3519
subst 16025 127 0 2795 15262
subst 15852 1912 17 16024 16026
mp 5188 2795 16027
intro 16028
mp 13341 16014 16029
intro 16030
dne 16031
mp 5188 2795 16032
intro 16033
gen 16034
mp 578 2795 16035
intro 16036
dne 16037
intro 16038
intro 16039
gen 16040
gen 16041
gen 16042
mp 1622 15851 16043
intro 16044
mp 1566 2795 15811
spec 1576 1 2795
mp 517 16047 2795
intro 16048
intro 16049
mp 1579 16046 16050
intro 16051
intro 16052
gen 16053
gen 16054
gen 16055
gen 16056
mp 1606 16045 16057
intro 16058
mp 782 14316 13753
mp 14123 2795 2795
intro 16061
intro 16062
mp 14125 2795 16063
intro 16064
dne 16065
mp 657 16066 15992
= 127 17
imp 16068 202
= 7590 271
imp 16070 89
imp 12328 16071
imp 16072 89
= 142 127
imp 16074 1553
imp 16075 89
imp 16073 16076
imp 14351 16077
spec 14380 17 14436
spec 16078 1 16079
mp 14342 16080 2795
mp 14119 16081 2795
mp 16068 2795 2795
intro 16083
intro 16084
mp 16069 16082 16085
intro 16086
dne 16087
intro 16088
mp 14116 2795 2795
intro 16090
intro 16091
mp 14118 2795 16092
intro 16093
dne 16094
mp 14116 16089 16095
intro 16096
mp 1545 2795 2795
intro 16098
intro 16099
mp 14118 2795 16100
intro 16101
dne 16102
mp 1545 16097 16103
intro 16104
mp 14119 16105 2795
mp 16068 2795 16106
intro 16107
gen 16108
mp 14121 16067 16109
intro 16110
dne 16111
intro 16112
mp 1572 16113 14494
intro 16114
mp 1570 16115 14502
intro 16116
mp 1575 16117 2795
mp 37 2795 16118
intro 16119
gen 16120
mp 1577 16060 16121
intro 16122
dne 16123
mp 119 2795 16124
intro 16125
mp 1583 2795 2795
intro 16127
intro 16128
mp 1594 2795 16129
intro 16130
dne 16131
mp 1564 16132 2795
subst 2378 1 0 16133 3758
mp 1566 2795 2795
intro 16135
intro 16136
mp 1581 2795 16137
intro 16138
dne 16139
mp 1564 16140 2795
subst 1552 0 1 16134 16141
mp 119 2795 16142
intro 16143
mp 1854 16126 16144
intro 16145
dne 16146
intro 16147
intro 16148
gen 16149
gen 16150
gen 16151
gen 16152
mp 1601 16059 16153
intro 16154
spec 484 142 2795
= 249 315
imp 16157 89
all 16158
imp 16159 89
= 249 317
imp 16161 89
all 16162
imp 16163 89
imp 6650 253
imp 16164 16165
spec 5158 183 5159
spec 16166 142 16167
spec 15798 17 15799
mp 13746 16169 13748
mp 16160 16168 16170
intro 14449
intro 16172
mp 1540 2795 16173
intro 16174
dne 16175
mp 1535 16171 16176
mp 12324 16156 16177
= 142 17
imp 1551 89
imp 16179 16180
imp 16181 89
= 848 6
imp 16183 89
all 16184
imp 16185 89
* 208 142
+ 16187 127
= 16188 271
imp 16189 89
imp 16186 16190
imp 16191 89
* 208 17
+ 16193 5
= 16194 271
imp 16195 89
imp 188 16196
imp 16197 89
= 128 345
imp 16199 89
all 16200
imp 16201 89
= 7058 5
imp 16203 89
all 16204
imp 16205 89
= 8 271
imp 16207 89
all 16208
imp 16209 89
imp 16210 3492
imp 16206 16211
spec 229 142 2795
spec 16212 17 16213
* 6 127
+ 16215 17
= 16216 291
+ 58 142
= 16218 291
imp 16219 661
imp 16217 16220
imp 6766 16221
= 848 315
imp 16223 89
all 16224
imp 16225 89
* 183 5
+ 16227 127
= 16228 363
* 183 1
+ 16230 345
= 16231 363
imp 16232 219
imp 16229 16233
imp 16226 16234
all 16235
= 2722 317
imp 16237 89
all 16238
imp 16239 89
+ 4287 142
= 16241 415
= 872 415
imp 16243 219
imp 16242 16244
imp 16240 16245
all 16246
all 16247
= 854 2168
= 857 2168
imp 16250 219
imp 16249 16251
imp 853 16252
all 16253
all 16254
all 16255
= 854 2859
= 857 2859
imp 16258 219
imp 16257 16259
imp 853 16260
all 16261
all 16262
all 16263
all 16264
spec 866 271 2795
spec 16265 1 16266
spec 16256 5 16267
spec 16248 127 16268
spec 16236 17 16269
spec 16222 142 16270
mp 188 16271 2795
mp 16195 16272 2795
mp 16189 16273 2795
mp 4150 16214 16274
= 2722 183
imp 16276 89
all 16277
imp 16278 89
* 6 345
+ 16280 142
= 16281 291
+ 58 17
= 16283 291
imp 16284 16210
imp 16282 16285
imp 16279 16286
= 4017 315
imp 16288 89
all 16289
imp 16290 89
+ 16227 345
= 16292 363
+ 16230 127
= 16294 363
imp 16295 219
imp 16293 16296
imp 16291 16297
all 16298
= 4318 317
imp 16300 89
all 16301
imp 16302 89
+ 4287 271
= 16304 415
imp 16305 16244
imp 16303 16306
all 16307
all 16308
spec 16256 127 16267
spec 16309 5 16310
spec 16299 142 16311
spec 16287 17 16312
mp 16186 16313 2795
mp 16189 16314 2795
mp 16195 16315 2795
mp 16202 16275 16316
mp 16179 2795 16317
+ 16187 5
= 16188 16319
= 7679 42
imp 16321 16179
= 9275 13
imp 16323 14374
all 16324
spec 46 127 2795
spec 16325 5 16326
spec 16322 16187 16327
= 16281 1
= 16216 16283
refl 142
law 16331
subst 2707 142 17 16317 16332
refl 16194
law 16334
subst 16330 17 142 16333 16335
= 1 16216
subst 16337 16194 271 2795 16335
subst 5305 16194 16319 16336 16338
subst 16329 271 16319 16339 2795
mp 16320 16328 16340
mp 1551 16318 16341
intro 16342
intro 16343
mp 16195 2795 2795
intro 16345
intro 16346
mp 16197 2795 16347
intro 16348
dne 16349
mp 16195 16344 16350
intro 16351
mp 188 2795 2795
intro 16353
intro 16354
mp 16197 2795 16355
intro 16356
dne 16357
mp 188 16352 16358
intro 16359
+ 1244 17
= 16361 291
imp 16362 89
imp 2935 16363
imp 16364 89
subst 16365 345 208 2795 2795
mp 16198 16360 16366
intro 16367
mp 16189 2795 2795
intro 16369
intro 16370
mp 16191 2795 16371
intro 16372
dne 16373
mp 16189 16368 16374
intro 16375
mp 16186 2795 2795
intro 16377
intro 16378
mp 16191 2795 16379
intro 16380
dne 16381
mp 16186 16376 16382
intro 16383
+ 5887 142
= 16385 291
imp 16386 89
imp 6593 16387
imp 16388 89
subst 16389 345 208 2795 2795
mp 16192 16384 16390
mp 16182 2795 16391
intro 16392
gen 16393
mp 12706 16178 16394
intro 16395
dne 16396
intro 16397
intro 16398
gen 16399
gen 16400
gen 16401
gen 16402
gen 16403
gen 16404
mp 1563 16155 16405
intro 16406
imp 2215 89
imp 414 16408
imp 253 16409
all 16410
imp 16411 89
imp 462 16412
imp 16413 89
imp 16414 89
imp 219 16415
imp 16416 89
imp 16417 89
imp 253 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 410 16423
imp 253 16424
imp 393 2210
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 445 8701
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 414 16436
imp 253 16437
all 16438
imp 16439 89
imp 16430 16440
imp 16441 89
imp 16442 89
imp 219 16443
imp 16444 89
imp 16445 89
imp 253 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 2340 16451
imp 253 16452
all 16453
spec 482 17 2795
spec 16454 5 16455
spec 16425 1 16456
mp 253 16457 2795
mp 362 16458 2795
imp 2215 1506
imp 1506 2215
imp 16461 89
imp 16460 16462
imp 16463 89
all 16464
imp 16465 89
imp 253 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
spec 16469 1 2795
imp 512 16408
imp 253 16473
all 16474
imp 9673 89
imp 1570 16476
imp 253 16477
all 16478
imp 16479 2216
imp 10861 16480
imp 782 16481
imp 10561 8701
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 9831 89
imp 512 16488
imp 253 16489
all 16490
imp 9673 1506
imp 16491 16492
imp 16487 16493
imp 566 16494
all 16495
imp 1243 9816
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 445 9846
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 512 16507
imp 253 16508
all 16509
imp 393 9816
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 16515 1506
imp 16510 16516
imp 16501 16517
imp 566 16518
all 16519
all 16520
spec 1513 142 2795
spec 16521 127 16522
spec 16496 5 16523
spec 16482 1 16524
mp 566 16525 2795
mp 10845 16526 2795
mp 16475 16527 2795
mp 462 16528 2795
intro 16529
mp 1515 2795 16530
imp 5886 2210
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
* 415 271
= 184 16537
imp 16538 89
all 16539
imp 16540 89
imp 16541 2875
all 16542
all 16543
* 4446 5
s 16545
= 316 16546
imp 16547 89
all 16548
imp 16549 89
* 1 16546
+ 16551 127
= 17 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16550 16557
imp 16558 89
imp 16559 89
imp 16544 16560
imp 16561 89
imp 16562 89
imp 270 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 8701
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 1457 3091
all 16577
all 16578
imp 16579 1478
imp 16580 89
imp 16581 89
imp 270 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 9816
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
all 16595
imp 9673 16596
spec 9934 142 9935
spec 16597 17 16598
mp 10861 16599 2795
spec 16576 1 16600
subst 9673 70 5 2795 16601
mp 16536 2795 16602
intro 16603
gen 16604
mp 1505 2795 16605
intro 16606
dne 16607
intro 16608
mp 1516 16531 16609
intro 16610
gen 16611
mp 1520 9533 16612
intro 16613
mp 1523 16472 16614
intro 16615
intro 16616
mp 466 2795 2795
intro 16618
intro 16619
mp 468 2795 16620
intro 16621
dne 16622
mp 466 16617 16623
intro 16624
mp 410 2795 2795
intro 16626
intro 16627
mp 468 2795 16628
intro 16629
dne 16630
mp 410 16625 16631
intro 16632
mp 469 2795 2795
intro 16634
intro 16635
mp 471 2795 16636
intro 16637
dne 16638
mp 469 16633 16639
intro 16640
mp 219 2795 2795
intro 16642
intro 16643
mp 471 2795 16644
intro 16645
dne 16646
mp 219 16641 16647
intro 16648
mp 472 2795 2795
intro 16650
intro 16651
mp 474 2795 16652
intro 16653
dne 16654
mp 472 16649 16655
intro 16656
mp 474 2795 9535
intro 16658
dne 16659
mp 253 16657 16660
intro 16661
mp 475 16662 2795
mp 16471 2795 16663
intro 16664
gen 16665
mp 477 16459 16666
intro 16667
dne 16668
intro 16669
intro 16670
gen 16671
gen 16672
gen 16673
mp 1531 16407 16674
intro 16675
imp 1613 89
all 16677
spec 525 1 2795
spec 524 5 16679
mp 566 16680 2795
imp 1545 16476
imp 253 16682
spec 16683 1 2795
mp 253 16684 6161
mp 1570 16685 2795
+ 8449 271
= 184 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 2184
all 16692
all 16693
+ 7617 142
s 16695
* 16696 5
s 16697
= 316 16698
imp 16699 89
all 16700
imp 16701 89
* 1 16698
+ 16703 127
= 17 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16702 16709
imp 16710 89
imp 16711 89
imp 16694 16712
imp 16713 89
imp 16714 89
imp 270 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 2210
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 8791 8701
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
+ 8732 271
= 184 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 2875
all 16739
all 16740
+ 2292 142
s 16742
* 16743 5
s 16744
= 316 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 127
= 17 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
imp 16758 89
imp 16741 16759
imp 16760 89
imp 16761 89
imp 270 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 16770 8701
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 9673
imp 16733 16776
imp 3961 9816
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 1342 3091
all 16783
all 16784
imp 16785 1363
imp 16786 89
imp 16787 89
imp 270 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 9816
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 9831
imp 16782 16802
all 16803
imp 1243 9846
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 1374 9846
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 9861
imp 16809 16815
all 16816
all 16817
spec 1384 345 2795
spec 16818 142 16819
spec 16804 163 16820
spec 16777 1 16821
imp 8528 8701
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 8581 2210
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
spec 16597 127 16598
mp 16832 16833 2795
spec 16827 5 16834
mp 8489 16822 16835
+ 161 5
= 1 16837
refl 1584
law 16839
subst 16838 1584 17 2795 16840
subst 9673 17 1584 16841 2795
mp 16728 16836 16842
mp 2215 16686 16843
intro 16844
dne 16845
mp 1730 2795 16846
intro 16847
spec 1728 5 2795
= 161 162
+ 163 0
+ 161 0
= 1 16852
= 16852 1
= 16852 6360
refl 16851
law 16856
subst 16855 163 5230 5243 16857
subst 16854 7522 5230 7528 16858
subst 16853 16851 5230 16859 16857
subst 15852 5230 16851 16860 5243
subst 16850 0 1 3759 16861
subst 15852 1584 17 2795 16862
mp 5188 16849 16863
intro 16864
mp 1730 2795 16865
intro 16866
mp 207 16848 16867
intro 16868
dne 16869
intro 16870
mp 1607 2795 2795
intro 16872
intro 16873
mp 1609 2795 16874
intro 16875
dne 16876
mp 1607 16871 16877
intro 16878
mp 1609 2795 14499
intro 16880
dne 16881
mp 1570 16879 16882
intro 16883
mp 1610 16884 2795
mp 1730 2795 16885
intro 16886
gen 16887
mp 1612 2795 16888
intro 16889
dne 16890
mp 579 2795 16891
intro 16892
gen 16893
mp 16678 16681 16894
intro 16895
dne 16896
intro 16897
intro 16898
intro 16899
intro 16900
gen 16901
gen 16902
gen 16903
gen 16904
mp 1514 16676 16905
intro 16906
* 291 1022
= 184 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 379
all 16913
all 16914
* 345 317
s 16916
* 16917 5
s 16918
= 316 16919
imp 16920 89
all 16921
imp 16922 89
* 1 16919
+ 16924 127
= 17 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16923 16930
imp 16931 89
imp 16932 89
imp 16915 16933
imp 16934 89
imp 16935 89
imp 270 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 405
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 1494 16949
all 16950
= 184 9093
imp 16952 89
all 16953
imp 16954 89
imp 16955 311
all 16956
all 16957
* 142 0
s 16959
* 16960 5
s 16961
= 316 16962
imp 16963 89
all 16964
imp 16965 89
* 1 16962
+ 16967 127
= 17 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16966 16973
imp 16974 89
imp 16975 89
imp 16958 16976
imp 16977 89
imp 16978 89
imp 270 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 357
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
ind 1494
* 1 0
= 1 14576
mul0 1
law 16996
refl 16994
law 16998
subst 16995 16994 0 16997 16999
imp 1157 550
imp 17001 89
imp 17002 89
imp 270 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
+ 51 1101
+ 51 1103
= 17012 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17011 17021
imp 17022 89
imp 4823 357
imp 17024 89
imp 17025 89
spec 17026 51 2795
spec 561 5 2795
mp 17011 2795 17028
= 347 1080
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 1395 17 2795
spec 17036 51 17037
mp 17020 17029 17038
intro 17039
mp 17023 17027 17040
intro 17041
subst 410 0 16994 17000 17042
mp 16992 16993 17043
+ 59 5
+ 69 17
= 17046 1
+ 64 5
* 17 6
= 1 17049
= 17049 1
* 17 6384
= 17052 1
+ 5 64
spec 14212 64 14213
+ 11016 69
= 17056 1
+ 5 59
+ 17 69
= 17059 25
refl 17058
law 17061
subst 17060 59 64 3522 17062
+ 1 69
= 17056 17064
refl 8008
law 17066
subst 17065 7999 5 6850 17067
subst 17057 17058 17054 17063 17068
* 17 249
+ 11016 70
= 17070 17071
* 127 8
+ 163 575
= 17073 17074
all 17075
spec 74 5 2795
spec 17076 51 17077
spec 17072 1 17078
subst 17053 8008 17054 17069 17079
subst 17053 17054 17048 17055 17080
= 17049 70
refl 236
law 17083
subst 17082 208 249 7379 17084
subst 17051 8007 17048 17081 17085
subst 17050 236 17048 17086 17084
= 17046 42
refl 17045
law 17089
subst 17088 59 64 3522 17090
subst 17047 17048 236 17087 17091
= 184 2112
imp 17093 89
all 17094
imp 17095 89
imp 17096 431
all 17097
all 17098
* 11587 5
s 17100
= 316 17101
imp 17102 89
all 17103
imp 17104 89
* 1 17101
+ 17106 127
= 17 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17105 17112
imp 17113 89
imp 17114 89
imp 17099 17115
imp 17116 89
imp 17117 89
imp 270 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 457
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
+ 2112 271
= 184 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 431
all 17137
all 17138
+ 11586 142
s 17140
* 17141 5
s 17142
= 316 17143
imp 17144 89
all 17145
imp 17146 89
* 1 17143
+ 17148 127
= 17 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17147 17154
imp 17155 89
imp 17156 89
imp 17139 17157
imp 17158 89
imp 17159 89
imp 270 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 457
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 462 17173
imp 17131 17174
imp 1342 2184
all 17176
all 17177
imp 17178 1363
imp 17179 89
imp 17180 89
imp 270 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 2210
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 2215 17194
imp 16536 17195
all 17196
imp 1243 8701
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 393 8701
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 1374 8701
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17207 17212
imp 17202 17213
all 17214
all 17215
spec 1451 127 2795
spec 17216 17 17217
spec 17197 59 17218
spec 17175 5 17219
mp 1494 17220 2795
mp 1337 17221 2795
subst 462 17045 236 17092 17222
intro 17223
gen 17224
mp 16951 17044 17225
intro 17226
gen 17227
gen 17228
gen 17229
mp 1499 16907 17230
intro 17231
+ 363 291
= 184 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 431
all 17238
all 17239
s 15448
* 17241 5
s 17242
= 316 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 127
= 17 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
imp 17256 89
imp 17240 17257
imp 17258 89
imp 17259 89
imp 270 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 457
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
+ 415 363
= 184 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 2184
all 17279
all 17280
s 1338
* 17282 5
s 17283
= 316 17284
imp 17285 89
all 17286
imp 17287 89
* 1 17284
+ 17289 127
= 17 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17288 17295
imp 17296 89
imp 17297 89
imp 17281 17298
imp 17299 89
imp 17300 89
imp 270 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 2210
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
= 2080 17243
imp 17315 89
all 17316
imp 17317 89
+ 17248 1536
= 17 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 17318 17324
imp 17325 89
imp 17326 89
imp 17240 17327
imp 17328 89
imp 17329 89
imp 270 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 10466
imp 17339 89
spec 17312 59 2795
= 1296 17284
imp 17342 89
all 17343
imp 17344 89
+ 17289 1294
= 17 17346
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 17345 17351
imp 17352 89
imp 17353 89
imp 17281 17354
imp 17355 89
imp 17356 89
imp 270 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 10856 17365
+ 2168 271
= 184 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 2875
all 17372
all 17373
+ 363 142
s 17375
* 17376 5
s 17377
= 4418 17378
imp 17379 89
all 17380
imp 17381 89
* 1 17378
+ 17383 3493
= 17 17384
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17382 17389
imp 17390 89
imp 17391 89
imp 17374 17392
imp 17393 89
imp 17394 89
imp 270 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 3837 17403
all 17404
+ 2859 271
= 184 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 3091
all 17411
all 17412
+ 415 142
s 17414
* 17415 5
s 17416
= 1296 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 1294
= 17 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
imp 17430 89
imp 17413 17431
imp 17432 89
imp 17433 89
imp 270 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 3889 17442
all 17443
all 17444
imp 8581 17445
imp 1290 3162
all 17447
all 17448
imp 17449 1314
imp 17450 89
imp 17451 89
imp 270 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 3454 17460
all 17461
all 17462
imp 3837 17463
all 17464
spec 1331 142 2795
spec 17465 127 17466
spec 17446 5 17467
mp 2683 17468 2795
spec 17405 17 17469
spec 17366 1 17470
mp 2694 17471 2795
mp 17338 2795 17472
mp 10465 17473 10775
intro 17474
mp 17340 17341 17475
intro 17476
intro 17477
mp 10841 2795 8656
intro 17479
dne 17480
mp 456 17478 17481
intro 17482
mp 2694 2795 2795
intro 17484
intro 17485
mp 10841 2795 17486
intro 17487
dne 17488
mp 2694 17483 17489
intro 17490
mp 10842 17491 2795
mp 17314 2795 17492
intro 17493
gen 17494
mp 10844 2795 17495
intro 17496
dne 17497
intro 17498
mp 1333 2795 10801
intro 17500
dne 17501
mp 404 17499 17502
intro 17503
mp 1333 2795 5988
intro 17505
dne 17506
mp 1243 17504 17507
intro 17508
mp 1334 17509 2795
mp 17273 2795 17510
intro 17511
gen 17512
mp 1336 2795 17513
intro 17514
dne 17515
intro 17516
intro 17517
gen 17518
gen 17519
gen 17520
gen 17521
mp 1452 17232 17522
intro 17523
+ 1536 394
= 17525 1432
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
+ 1536 396
= 1431 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
+ 2300 446
+ 1461 448
= 17541 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
+ 1461 446
= 17550 14718
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
= 17541 14718
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17557 17564
imp 17549 17565
+ 7617 2199
= 17567 13977
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
= 17567 10625
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 10664 17581
imp 17574 17582
all 17583
+ 127 3178
= 11007 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
= 11007 10684
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 10691 17599
imp 17592 17600
all 17601
all 17602
spec 1099 142 2795
spec 17603 163 17604
spec 17584 69 17605
spec 17566 70 17606
+ 345 448
= 14859 17608
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
+ 7063 446
+ 3671 448
= 17616 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17615 17624
+ 291 2199
= 17626 13977
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
+ 3559 2199
+ 646 2201
= 17634 17635
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17633 17642
all 17643
+ 161 8691
+ 646 3178
= 17645 17646
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17592 17653
all 17654
all 17655
spec 1137 142 2795
spec 17656 127 17657
spec 17644 17 17658
spec 17625 5 17659
mp 1421 17660 2795
mp 17540 17607 17661
+ 142 446
= 17663 13958
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
+ 1397 446
+ 1399 448
= 17671 17672
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17670 17679
+ 345 2199
= 17681 13977
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
+ 1881 2199
= 17689 10893
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17688 17696
all 17697
+ 1399 3178
= 11015 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17592 17706
all 17707
all 17708
spec 1411 142 2795
spec 17709 5 17710
spec 17698 1 17711
spec 17680 17 17712
mp 1430 17713 2795
mp 17532 17662 17714
intro 17715
intro 17716
gen 17717
gen 17718
gen 17719
gen 17720
gen 17721
mp 1446 17524 17722
intro 17723
+ 1030 394
+ 6019 396
= 17725 17726
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
+ 10015 446
+ 9631 448
= 17734 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
* 271 646
+ 1030 17743
= 17744 17726
imp 17745 89
all 17746
imp 17747 89
spec 17740 69 2795
+ 1397 13583
+ 1399 12991
= 17750 17751
spec 17746 70 2795
= 17744 1
* 17 1070
* 127 15009
= 17756 1
* 17 1071
* 127 13946
= 17759 1
* 1 1881
+ 17761 1399
* 271 163
+ 6019 17763
= 1 17764
= 17764 1
+ 1399 17761
+ 6019 1
+ 1 6019
= 17768 17769
spec 15 1399 2795
spec 17770 17761 17771
= 17764 17768
= 17763 1
* 345 3519
* 271 5230
= 17776 1
* 1 3671
* 5 3493
= 17779 59
spec 12429 17 12430
refl 17778
law 17782
subst 17780 3671 1881 17781 17783
* 5887 17
= 3378 3537
spec 85 345 3512
spec 17786 17 17787
* 348 17
* 394 127
= 17790 1244
refl 17789
law 17792
subst 17791 348 5887 12690 17793
= 1 17790
spec 12451 1 12452
spec 12994 17 17796
subst 17795 17789 17775 17797 17793
subst 17777 17789 17785 17794 17798
subst 17777 17785 17778 17788 17799
subst 17777 17778 17761 17784 17800
= 17763 396
refl 12991
law 17803
subst 17802 70 3519 10318 17804
subst 17774 17775 17761 17801 17805
refl 17751
law 17807
subst 17773 12991 17761 17806 17808
subst 17766 17767 17762 17772 17809
subst 17765 17751 17762 17810 17808
+ 5887 127
* 17 17812
+ 1139 142
* 127 17814
= 17815 1
* 17 5887
+ 17817 1399
* 127 1139
+ 17819 6019
= 17820 17769
= 17819 1
* 3519 345
spec 13533 345 13534
* 70 345
* 163 271
= 17826 3503
refl 17825
law 17828
subst 17827 70 3519 10318 17829
= 1 17826
spec 3529 345 13542
subst 17831 17825 17817 17832 17829
subst 17822 17825 17823 17830 17833
subst 17822 17823 17761 17824 17834
refl 17818
law 17836
subst 17821 17817 17761 17835 17837
+ 1139 1
* 127 17839
+ 17819 575
= 17840 17841
* 142 8
+ 1101 1103
= 17843 17844
all 17845
spec 74 17 2795
spec 17846 5887 17847
spec 17842 127 17848
subst 17816 17818 17762 17838 17849
= 17759 575
+ 127 5887
spec 7680 5887 7681
= 13946 143
subst 17854 348 5887 12690 15110
subst 15011 17852 17812 17853 17855
refl 17758
law 17857
subst 17851 1071 17812 17856 17858
subst 17760 17813 17762 17850 17859
subst 17760 17762 17751 17811 17860
= 17756 575
refl 17755
law 17863
subst 17862 1070 1071 2795 17864
subst 17757 17758 17751 17861 17865
* 5 1881
+ 17867 1397
= 1 17756
+ 531 142
* 17 17870
+ 12436 345
* 127 17872
= 17873 1
* 17 531
+ 17875 1397
* 127 12436
+ 17877 1030
+ 1 1030
= 17878 17879
= 17877 1
* 3508 345
spec 15134 345 15135
* 69 345
* 646 271
= 17885 3503
refl 17884
law 17887
subst 17886 69 3508 6053 17888
= 1 17885
spec 15144 345 15145
subst 17890 17884 17875 17891 17888
subst 17881 17884 17882 17889 17892
subst 17881 17882 17867 17883 17893
refl 17876
law 17895
subst 17880 17875 17867 17894 17896
+ 12436 1
* 127 17898
+ 17877 575
= 17899 17900
spec 17846 531 17847
spec 17901 142 17902
subst 17874 17876 17868 17897 17903
+ 142 531
spec 9276 531 9277
= 15009 4146
refl 1070
law 17908
subst 17907 346 531 12444 17909
subst 15010 17905 17870 17906 17910
subst 17862 1070 17870 17911 17864
subst 17757 17871 17868 17904 17912
subst 17869 17755 17868 17913 17864
+ 1397 17867
+ 1030 1
= 17916 17879
spec 15 1397 2795
spec 17917 17867 17918
= 17744 17916
= 17743 1
* 345 3508
* 271 1399
= 17923 1
* 5 3671
* 17 3493
= 17926 70
refl 17925
law 17928
subst 17927 3671 1881 17781 17929
* 531 17
spec 12439 17 12440
* 346 17
* 7063 127
= 17934 1244
refl 17933
law 17936
subst 17935 346 531 12444 17937
= 1 17934
spec 12450 17 12453
subst 17939 17933 17922 17940 17937
subst 17924 17933 17931 17938 17941
subst 17924 17931 17925 17932 17942
subst 17924 17925 17867 17930 17943
= 17743 396
refl 13583
law 17946
subst 17945 69 3508 6053 17947
subst 17921 17922 17867 17944 17948
refl 17750
law 17950
subst 17920 13583 17867 17949 17951
subst 17754 17915 17868 17919 17952
subst 17754 17868 17755 17914 17953
subst 17754 17755 17751 17866 17954
mp 17752 17753 17955
intro 17956
mp 17748 17749 17957
intro 17958
mp 17742 2795 17959
intro 17960
gen 17961
mp 1074 2795 17962
intro 17963
dne 17964
mp 17733 2795 17965
intro 17966
gen 17967
mp 1077 2795 17968
intro 17969
dne 17970
intro 17971
gen 17972
gen 17973
gen 17974
gen 17975
mp 1412 17724 17976
intro 17977
= 14926 14086
imp 17979 89
all 17980
imp 17981 89
spec 1392 0 2795
+ 1 14576
= 17984 17984
spec 17980 0 2795
refl 17984
law 17987
mp 17985 17986 17988
intro 17989
mp 17982 17983 17990
intro 17991
gen 17992
gen 17993
mp 1396 17978 17994
intro 17995
+ 161 2199
= 17997 2202
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
+ 161 2201
= 2200 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
+ 1294 3178
= 10683 18013
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
= 10692 10684
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 10691
imp 18020 18028
spec 10937 70 10959
spec 18029 51 18030
= 17997 10625
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
= 8692 18013
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18027 18045
spec 10985 70 10986
spec 18046 1 18047
+ 7389 3178
= 8692 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
+ 3671 8691
= 18057 10693
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 10682 18064
= 10704 10920
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
+ 7063 5350
+ 646 3231
= 18073 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18072 18081
all 18082
+ 161 9835
+ 646 9837
= 18084 18085
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 10946 18092
all 18093
all 18094
spec 1137 271 2795
spec 18095 17 18096
spec 18083 51 18097
spec 18065 1 18098
mp 10656 18099 2795
subst 18056 70 70 8428 18100
subst 18027 55 1 3043 18101
mp 18038 18048 18102
mp 18012 18031 18103
= 848 17284
imp 18105 89
all 18106
imp 18107 89
+ 17289 142
= 17 18109
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
imp 18108 18114
imp 18115 89
imp 18116 89
imp 17281 18117
imp 18118 89
imp 18119 89
imp 270 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
+ 2168 415
= 184 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 2875
all 18134
all 18135
s 17233
* 18137 5
s 18138
= 7457 18139
imp 18140 89
all 18141
imp 18142 89
* 1 18139
+ 18144 2300
= 17 18145
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 18143 18150
imp 18151 89
imp 18152 89
imp 18136 18153
imp 18154 89
imp 18155 89
imp 270 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
= 316 18139
imp 18165 89
all 18166
imp 18167 89
+ 18144 127
= 17 18169
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 18168 18174
imp 18175 89
imp 18176 89
imp 18136 18177
imp 18178 89
imp 18179 89
imp 270 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 8416
imp 18164 18189
+ 2859 2168
= 184 18191
imp 18192 89
all 18193
imp 18194 89
imp 18195 3091
all 18196
all 18197
s 17274
* 18199 5
s 18200
= 848 18201
imp 18202 89
all 18203
imp 18204 89
* 1 18201
+ 18206 142
= 17 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 18205 18212
imp 18213 89
imp 18214 89
imp 18198 18215
imp 18216 89
imp 18217 89
imp 270 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
= 316 18201
imp 18227 89
all 18228
imp 18229 89
+ 18206 127
= 17 18231
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
imp 18230 18236
imp 18237 89
imp 18238 89
imp 18198 18239
imp 18240 89
imp 18241 89
imp 270 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 18250 119
imp 18226 18251
all 18252
spec 8860 15341 8861
spec 18253 70 18254
spec 18190 5 18255
= 4418 18139
imp 18257 89
all 18258
imp 18259 89
+ 18144 3493
= 17 18261
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 18260 18266
imp 18267 89
imp 18268 89
imp 18136 18269
imp 18270 89
imp 18271 89
imp 270 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 10877 18280
= 4585 17417
imp 18282 89
all 18283
imp 18284 89
+ 17422 4583
= 17 18286
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
imp 18285 18291
imp 18292 89
imp 18293 89
imp 17413 18294
imp 18295 89
imp 18296 89
imp 270 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
imp 3889 18305
all 18306
imp 8557 4405
imp 18308 89
imp 18309 89
imp 270 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
= 1296 4630
imp 18319 89
all 18320
imp 18321 89
+ 4635 1294
= 17 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18322 18328
imp 18329 89
imp 18330 89
imp 4623 18331
imp 18332 89
imp 18333 89
imp 270 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 3454 18342
all 18343
all 18344
imp 5003 18345
spec 9483 142 9484
spec 18346 17 18347
mp 18318 18348 2795
spec 18307 127 18349
spec 18281 1 18350
mp 10856 18351 2795
mp 17365 18256 18352
mp 18128 18353 2795
subst 8431 70 5 18354 8428
subst 8700 5 70 18355 2795
mp 18004 18104 18356
mp 2209 10884 18357
intro 18358
mp 10858 10883 18359
intro 18360
mp 10882 2795 18361
intro 18362
gen 18363
mp 10863 10866 18364
intro 18365
dne 18366
intro 18367
mp 17269 2795 8656
intro 18369
dne 18370
mp 456 18368 18371
intro 18372
mp 17268 2795 2795
intro 18374
intro 18375
mp 17269 2795 18376
intro 18377
dne 18378
mp 17268 18373 18379
intro 18380
mp 17270 18381 2795
mp 10861 2795 18382
intro 18383
gen 18384
mp 17272 2795 18385
intro 18386
dne 18387
intro 18388
mp 404 18389 17502
intro 18390
mp 1243 18391 17507
intro 18392
mp 1334 18393 2795
mp 10845 2795 18394
intro 18395
gen 18396
mp 1336 2795 18397
intro 18398
dne 18399
intro 18400
intro 18401
gen 18402
gen 18403
gen 18404
gen 18405
mp 1385 17996 18406
intro 18407
+ 363 1022
= 184 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 431
all 18414
all 18415
+ 271 317
s 18417
* 18418 5
s 18419
= 1296 18420
imp 18421 89
all 18422
imp 18423 89
* 1 18420
+ 18425 1294
= 17 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18424 18431
imp 18432 89
imp 18433 89
imp 18416 18434
imp 18435 89
imp 18436 89
imp 270 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 5875 18445
all 18446
imp 1327 18447
all 18448
+ 291 0
= 184 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 379
all 18455
all 18456
+ 345 0
s 18458
* 18459 5
s 18460
= 2080 18461
imp 18462 89
all 18463
imp 18464 89
* 1 18461
+ 18466 1536
= 17 18467
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
imp 18465 18472
imp 18473 89
imp 18474 89
imp 18457 18475
imp 18476 89
imp 18477 89
imp 270 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 4851 18486
all 18487
ind 1327
+ 363 0
= 184 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 431
all 18495
all 18496
+ 271 0
s 18498
* 18499 5
s 18500
= 316 18501
imp 18502 89
all 18503
imp 18504 89
* 1 18501
+ 18506 127
= 17 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18505 18512
imp 18513 89
imp 18514 89
imp 18497 18515
imp 18516 89
imp 18517 89
imp 270 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
subst 6849 51 1 4875 6850
subst 6823 59 5 18527 6825
= 2722 4288
imp 18529 89
all 18530
imp 18531 89
+ 4293 345
= 17 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 18532 18538
imp 18539 89
imp 18540 89
imp 9125 18541
imp 18542 89
imp 18543 89
imp 270 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
= 1 7686
refl 9321
law 18554
subst 18553 9321 17 9325 18555
subst 18552 17 9321 18556 2795
subst 18526 5 59 18528 18557
intro 18558
gen 18559
mp 18488 18489 18560
imp 3343 2184
all 18562
all 18563
imp 18564 4786
imp 18565 89
imp 18566 89
imp 270 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 2653 2875
all 18576
all 18577
imp 18578 3401
imp 18579 89
imp 18580 89
imp 270 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 11510
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18575 18594
spec 11537 5 11538
spec 18595 1 18596
mp 5875 18597 2795
+ 415 3260
= 184 18599
imp 18600 89
all 18601
imp 18602 89
imp 18603 2184
all 18604
all 18605
+ 291 849
s 18607
* 18608 5
s 18609
= 7457 18610
imp 18611 89
all 18612
imp 18613 89
* 1 18610
+ 18615 2300
= 17 18616
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
imp 18614 18621
imp 18622 89
imp 18623 89
imp 18606 18624
imp 18625 89
imp 18626 89
imp 270 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
+ 2168 2714
= 184 18636
imp 18637 89
all 18638
imp 18639 89
imp 18640 2875
all 18641
all 18642
s 18409
* 18644 5
s 18645
= 316 18646
imp 18647 89
all 18648
imp 18649 89
* 1 18646
+ 18651 127
= 17 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18650 18657
imp 18658 89
imp 18659 89
imp 18643 18660
imp 18661 89
imp 18662 89
imp 270 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
* 575 345
* 1101 271
= 18673 1
* 127 5887
* 142 1139
= 18676 1103
subst 1657 5 5887 2795 3752
refl 18675
law 18679
subst 18677 5887 5 18678 18680
* 1 1030
= 1 18676
= 18676 1
* 1244 345
spec 13507 345 13508
= 18673 3503
refl 18672
law 18688
subst 18687 575 1244 13512 18689
= 1 18673
spec 12761 345 13517
subst 18691 18672 18675 18692 18689
subst 18684 18672 18685 18690 18693
subst 18684 18685 18682 18686 18694
subst 18683 18675 18682 18695 18680
subst 18674 18685 18682 18686 18690
subst 18674 18682 18675 18696 18697
subst 18674 18675 163 18681 18698
* 3494 415
s 18700
+ 18701 1
= 18702 4288
imp 18703 89
all 18704
imp 18705 89
+ 4293 18700
= 17 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 18706 18712
imp 18713 89
imp 18714 89
imp 4317 18715
imp 18716 89
imp 18717 89
imp 270 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
s 148
+ 142 183
+ 345 127
s 18729
= 18730 1
+ 17 142
+ 51 18732
+ 345 315
= 1 18734
= 18734 1
+ 142 9270
+ 345 7649
= 18738 1
+ 51 148
+ 51 18729
= 18741 249
spec 9276 17 9277
refl 18740
law 18744
subst 18742 148 18732 18743 18745
+ 345 249
+ 51 4146
= 18747 18748
+ 271 8
+ 5 7058
= 18750 18751
all 18752
spec 34 142 2795
spec 18753 51 18754
spec 18749 17 18755
subst 18739 18740 18733 18746 18756
= 18734 4146
refl 18728
law 18759
subst 18758 183 9270 9335 18760
subst 18736 18737 18733 18757 18761
subst 18735 18728 18733 18762 18760
+ 18732 51
+ 127 345
+ 18765 51
= 18766 1
+ 17 7651
+ 127 249
+ 51 128
= 18769 18770
+ 142 8
+ 5 143
= 18772 18773
all 18774
spec 34 17 2795
spec 18775 51 18776
spec 18771 142 18777
+ 17 7683
+ 345 51
+ 127 18780
= 18781 128
spec 9276 51 9277
refl 18779
law 18784
subst 18782 7683 7651 18783 18785
+ 18765 1
+ 127 4146
= 18787 18788
= 15362 18772
all 18790
spec 23 17 2795
spec 18791 142 18792
spec 18789 51 18793
subst 18767 18779 18768 18786 18794
subst 18767 18768 18733 18778 18795
s 18732
= 1 18766
+ 18732 0
s 18799
+ 18765 0
s 18801
= 18802 208
add0 18732
law 18804
refl 18800
law 18806
subst 18803 18799 18732 18805 18807
addS 18732 0
law 18809
subst 18767 18800 18797 18808 18810
refl 18764
law 18812
subst 18798 18764 18797 18811 18813
= 18730 208
refl 18727
law 18816
subst 18815 148 18732 18743 18817
subst 18731 18797 18764 18814 18818
subst 18731 18764 18733 18796 18819
subst 18731 18733 18728 18763 18820
+ 415 291
= 184 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 2184
all 18827
all 18828
+ 291 345
s 18830
* 18831 5
s 18832
= 4418 18833
imp 18834 89
all 18835
imp 18836 89
* 1 18833
+ 18838 3493
= 17 18839
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
imp 18837 18844
imp 18845 89
imp 18846 89
imp 18829 18847
imp 18848 89
imp 18849 89
imp 270 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
+ 2168 363
= 184 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 2875
all 18864
all 18865
s 1286
* 18867 5
s 18868
= 316 18869
imp 18870 89
all 18871
imp 18872 89
* 1 18869
+ 18874 127
= 17 18875
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
imp 18873 18880
imp 18881 89
imp 18882 89
imp 18866 18883
imp 18884 89
imp 18885 89
imp 270 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
s 18859
= 184 18895
imp 18896 89
all 18897
imp 18898 89
imp 18899 2875
all 18900
all 18901
* 127 415
s 18903
+ 18904 1
s 18867
* 18906 5
s 18907
= 18905 18908
imp 18909 89
all 18910
imp 18911 89
* 1 18908
+ 18913 18903
= 17 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18912 18919
imp 18920 89
imp 18921 89
imp 18902 18922
imp 18923 89
imp 18924 89
imp 270 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 18894 18933
= 3415 1035
imp 18935 89
all 18936
imp 18937 89
+ 1040 3413
= 17 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
imp 18946 89
imp 5044 18947
imp 18948 89
imp 18949 89
imp 270 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 3889 18958
all 18959
spec 1063 345 2795
spec 18960 148 18961
spec 18934 575 18962
= 4585 18869
imp 18964 89
all 18965
imp 18966 89
+ 18874 4583
= 17 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18967 18973
imp 18974 89
imp 18975 89
imp 18866 18976
imp 18977 89
imp 18978 89
imp 270 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18589 18987
spec 18988 1 2795
mp 5886 18989 2795
mp 18858 18963 18990
subst 18726 18727 18728 18821 18991
subst 18671 18672 163 18699 18992
intro 18993
mp 5888 2795 2795
intro 18995
intro 18996
mp 5890 2795 18997
intro 18998
dne 18999
mp 5888 18994 19000
intro 19001
mp 5886 2795 2795
intro 19003
intro 19004
mp 5890 2795 19005
intro 19006
dne 19007
mp 5886 19002 19008
intro 19009
mp 5891 19010 2795
mp 18635 2795 19011
intro 19012
gen 19013
mp 5893 18598 19014
intro 19015
dne 19016
intro 19017
gen 19018
intro 19019
gen 19020
mp 18449 18561 19021
intro 19022
gen 19023
gen 19024
gen 19025
mp 1332 18408 19026
intro 19027
imp 4773 5367
imp 19029 89
imp 19030 89
imp 270 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 4797 119
imp 19039 19040
all 19041
all 19042
imp 1283 19043
all 19044
imp 3020 2967
imp 19046 89
imp 19047 89
imp 270 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 4823 119
imp 19056 19057
all 19058
all 19059
ind 1283
spec 4889 5 4890
mp 19056 19062 2795
subst 1552 51 1 11478 19063
intro 19064
intro 19065
gen 19066
gen 19067
mp 19060 19061 19068
= 17 5240
imp 19070 89
imp 5853 19071
imp 19072 89
imp 19073 89
all 19074
imp 2721 5448
imp 19076 89
imp 19077 89
imp 270 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 8581 5889
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19086 19091
imp 1026 2184
all 19093
all 19094
imp 19095 1198
imp 19096 89
imp 19097 89
imp 270 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 10561 11510
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 19106 19111
all 19112
spec 1254 127 2795
spec 19113 17 19114
spec 19092 5 19115
mp 19039 19116 2795
= 12436 1
subst 1638 17 5887 11884 4008
= 12436 3503
imp 8557 4173
imp 19121 89
imp 19122 89
imp 270 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 4016 11804
imp 19132 89
imp 19133 89
imp 270 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 5003 1552
imp 19142 19143
imp 4059 4514
imp 19145 89
imp 19146 89
imp 270 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 4086 119
imp 19155 19156
all 19157
spec 19158 5 2795
spec 19144 1 19159
= 127 531
imp 19161 89
imp 19131 19162
mp 19131 2795 2795
intro 19164
intro 19165
mp 19163 2795 19166
intro 19167
dne 19168
mp 19131 19160 19169
mp 8581 19170 11892
refl 531
law 19172
subst 19120 5 1 19171 19173
subst 19118 5887 17 19119 19174
mp 19161 2795 2795
intro 19176
intro 19177
mp 19163 2795 19178
intro 19179
dne 19180
subst 4907 531 17 19175 19181
mp 16068 2795 19182
intro 19183
gen 19184
mp 11573 11582 19185
intro 19186
dne 19187
mp 37 2795 19188
intro 19189
gen 19190
mp 19075 19117 19191
intro 19192
dne 19193
intro 19194
intro 19195
gen 19196
gen 19197
intro 19198
gen 19199
mp 19045 19069 19200
gen 19201
mp 1285 19028 19202
intro 19203
imp 19075 89
= 127 5887
imp 19206 89
imp 8581 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
s 6661
= 7 19213
imp 19214 89
all 19215
imp 19216 89
* 1 19213
+ 19218 5
= 127 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 19217 19224
imp 19225 89
imp 19226 89
all 19227
= 345 283
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
imp 281 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
all 19238
spec 635 5 2795
spec 19239 1 19240
spec 633 127 19241
= 142 3503
imp 19243 89
imp 5003 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
spec 19247 1 2795
= 142 263
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
imp 261 19255
imp 19256 89
= 271 283
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 281 19262
imp 19263 89
= 271 423
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
imp 422 19269
imp 19270 89
imp 19264 19271
imp 2653 19272
all 19273
all 19274
= 184 2658
imp 19276 89
all 19277
imp 19278 89
+ 2663 17
= 142 19280
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 19279 19285
imp 19286 89
imp 19287 89
imp 19275 19288
imp 19289 89
imp 19290 89
imp 19257 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
spec 8579 17 2795
= 255 3681
imp 19298 89
all 19299
imp 19300 89
* 1 3681
+ 19302 51
= 127 19303
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
imp 19301 19308
imp 19309 89
* 295 142
s 19311
= 366 19312
imp 19313 89
all 19314
imp 19315 89
* 1 19312
+ 19317 364
= 345 19318
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 19316 19323
imp 19324 89
imp 1011 19325
imp 1213 19326
all 19327
all 19328
imp 19329 19227
imp 19330 89
imp 19331 89
imp 19310 19332
imp 19333 89
spec 19294 5 2795
mp 19310 2795 2795
= 316 2714
imp 19337 89
all 19338
imp 19339 89
= 7 677
imp 19341 89
all 19342
imp 19343 89
* 1 677
+ 19345 5
= 271 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19344 19351
imp 19352 89
* 2466 345
s 19354
= 418 19355
imp 19356 89
all 19357
imp 19358 89
* 1 19355
+ 19360 416
= 271 19361
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
imp 19359 19366
imp 19367 89
imp 19353 19368
imp 19340 19369
* 295 271
s 19371
= 2171 19372
imp 19373 89
all 19374
imp 19375 89
* 1 19372
+ 19377 2169
= 291 19378
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
imp 19376 19383
imp 19384 89
imp 815 19385
imp 3256 19386
all 19387
spec 19388 5 2795
spec 19370 1 19389
= 15556 3260
imp 19391 89
all 19392
imp 19393 89
= 15569 5
imp 19395 89
all 19396
imp 19397 89
imp 19398 2935
imp 14384 19399
spec 6771 271 6772
spec 19400 1022 19401
mp 1213 19402 2795
spec 117 271 2795
mp 19394 19403 19404
mp 3343 19390 19405
mp 1011 19406 2795
intro 19407
intro 19408
gen 19409
gen 19410
mp 19329 2795 19411
mp 19226 19412 2795
intro 19413
mp 19331 19336 19414
intro 19415
mp 19334 19335 19416
intro 19417
mp 19296 19297 19418
intro 19419
mp 8581 2795 19420
* 3350 17
s 19422
= 1141 19423
imp 19424 89
all 19425
imp 19426 89
* 1 19423
+ 19428 1139
= 127 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19427 19434
imp 19435 89
= 848 19423
imp 19437 89
all 19438
imp 19439 89
+ 19428 142
= 127 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19440 19446
imp 19447 89
* 2723 127
s 19449
= 2722 19450
imp 19451 89
all 19452
imp 19453 89
* 1 19450
+ 19455 345
= 142 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 19454 19461
imp 19462 89
= 7 19450
imp 19464 89
all 19465
imp 19466 89
+ 19455 5
= 142 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 19467 19473
imp 19474 89
imp 19475 4907
imp 19463 19476
* 3261 142
s 19478
= 184 19479
imp 19480 89
all 19481
imp 19482 89
* 1 19479
+ 19484 17
= 345 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 19483 19490
imp 19491 89
= 7 19479
imp 19493 89
all 19494
imp 19495 89
+ 19484 5
= 345 19497
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 19496 19502
imp 19503 89
imp 19504 119
imp 19492 19505
all 19506
= 184 677
imp 19508 89
all 19509
imp 19510 89
+ 19345 17
= 271 19512
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
imp 19511 19517
imp 19518 89
imp 19353 119
imp 19519 19520
all 19521
all 19522
= 291 751
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 749 19528
imp 19529 89
= 291 902
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 901 19535
imp 19536 89
imp 19537 119
imp 19530 19538
all 19539
all 19540
all 19541
spec 915 17 2795
spec 19542 5 19543
spec 19523 317 19544
spec 19507 127 19545
spec 19477 5887 19546
mp 19448 19547 2795
= 2722 849
imp 19549 89
all 19550
imp 19551 89
= 4017 1022
imp 19553 89
all 19554
imp 19555 89
* 1022 127
s 19557
= 7 19558
imp 19559 89
all 19560
imp 19561 89
* 1 19558
+ 19563 5
= 142 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19562 19569
imp 19570 89
= 294 19450
imp 19572 89
all 19573
imp 19574 89
+ 19455 292
= 142 19576
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 19575 19581
imp 19582 89
imp 19571 19583
imp 19556 19584
imp 3343 19326
all 19586
spec 19587 142 2795
spec 19585 1 19588
spec 107 317 2795
mp 19552 19589 19590
mp 19226 19591 2795
mp 19436 19548 19592
mp 19206 19421 19593
intro 19594
mp 19209 19250 19595
intro 19596
mp 19249 2795 19597
intro 19598
gen 19599
mp 19228 19242 19600
intro 19601
dne 19602
intro 19603
mp 1197 2795 2795
intro 19605
intro 19606
mp 1199 2795 19607
intro 19608
dne 19609
mp 1197 19604 19610
intro 19611
mp 1029 2795 2795
intro 19613
intro 19614
mp 1199 2795 19615
intro 19616
dne 19617
mp 1029 19612 19618
intro 19619
mp 1200 2795 2795
intro 19621
intro 19622
mp 1202 2795 19623
intro 19624
dne 19625
mp 1200 19620 19626
intro 19627
mp 270 2795 2795
intro 19629
intro 19630
mp 1202 2795 19631
intro 19632
dne 19633
mp 270 19628 19634
intro 19635
mp 1203 19636 2795
mp 19212 2795 19637
intro 19638
gen 19639
mp 1205 2795 19640
intro 19641
dne 19642
mp 19205 2795 19643
intro 19644
gen 19645
mp 1208 2795 19646
intro 19647
dne 19648
intro 19649
gen 19650
gen 19651
gen 19652
mp 1255 19204 19653
intro 19654
= 848 3681
imp 19656 89
all 19657
imp 19658 89
+ 19302 142
= 127 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19659 19665
imp 19666 89
= 7 3681
imp 19668 89
all 19669
imp 19670 89
+ 19302 5
= 127 19672
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 19671 19677
imp 19678 89
imp 19679 2634
imp 19667 19680
= 184 7390
imp 19682 89
all 19683
imp 19684 89
* 1 7390
+ 19686 17
= 142 19687
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
imp 19685 19692
imp 19693 89
= 7 7390
imp 19695 89
all 19696
imp 19697 89
+ 19686 5
= 142 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 19698 19704
imp 19705 89
imp 19706 119
imp 19694 19707
all 19708
= 271 751
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 749 19714
imp 19715 89
= 271 902
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 901 19721
imp 19722 89
imp 19723 119
imp 19716 19724
all 19725
all 19726
all 19727
spec 915 5 2795
spec 19728 1 19729
spec 913 0 19730
spec 19709 17 19731
spec 19681 51 19732
mp 1169 19733 2795
mp 270 19734 2795
intro 19735
mp 1169 2795 2795
intro 19737
intro 19738
mp 1171 2795 19739
intro 19740
dne 19741
mp 1169 19736 19742
intro 19743
mp 1157 2795 2795
intro 19745
intro 19746
mp 1171 2795 19747
intro 19748
dne 19749
mp 1157 19744 19750
intro 19751
mp 1172 2795 2795
intro 19753
intro 19754
mp 1174 2795 19755
intro 19756
dne 19757
mp 1172 19752 19758
intro 19759
mp 1174 2795 19631
intro 19761
dne 19762
mp 270 19760 19763
intro 19764
mp 1175 19765 2795
mp 7771 2795 19766
intro 19767
gen 19768
mp 1177 2795 19769
intro 19770
dne 19771
mp 2485 2795 19772
intro 19773
gen 19774
mp 1180 2795 19775
intro 19776
dne 19777
intro 19778
gen 19779
gen 19780
mp 1185 19655 19781
intro 19782
+ 1294 17743
= 19784 17533
imp 19785 89
all 19786
imp 19787 89
spec 17547 69 2795
+ 161 13583
+ 646 12991
= 19790 19791
spec 19786 70 2795
= 19784 1
* 1070 17
* 15009 127
= 19796 1
* 1071 17
* 13946 127
= 19799 1
+ 1536 17763
= 1 19801
= 19801 1
+ 1 17763
= 19801 19804
refl 19791
law 19806
subst 19805 646 1399 12298 19807
subst 19803 17751 17767 17809 19808
subst 19803 17767 17762 17772 19809
subst 19802 19791 17762 19810 19807
* 17812 17
* 17814 127
= 19813 1
+ 17785 646
* 1139 127
+ 19816 1536
= 19817 1
+ 17761 646
* 5 12731
+ 19820 1536
+ 19820 1
= 19821 19822
refl 19819
law 19824
subst 19823 646 1399 12298 19825
+ 1 1536
= 19817 19827
= 19816 1
subst 19829 17778 17761 17784 17788
refl 19815
law 19831
subst 19828 17785 17761 19830 19832
subst 19818 19819 17762 19826 19833
* 17814 1
+ 3378 1103
= 19835 19836
+ 3328 5
* 19838 1
+ 3329 59
= 19839 19840
all 19841
spec 80 5887 2795
spec 19842 127 19843
spec 19837 17 19844
subst 19814 19815 17762 19834 19845
= 19799 1244
refl 19798
law 19848
subst 19847 1071 17812 17856 19849
subst 19800 19812 17762 19846 19850
subst 19800 17762 19791 19811 19851
= 19796 1244
refl 19795
law 19854
subst 19853 1070 1071 2795 19855
subst 19797 19798 19791 19852 19856
= 1 19796
* 17870 17
* 17872 127
= 19860 1
+ 17931 161
* 12436 127
+ 19863 1294
= 19864 1
+ 17867 161
* 17 12731
+ 19867 1294
+ 19867 1
= 19868 19869
refl 19866
law 19871
subst 19870 161 1397 9289 19872
= 19864 9293
= 19863 1
subst 19875 17925 17867 17930 17932
refl 19862
law 19877
subst 19874 17931 17867 19876 19878
subst 19865 19866 17868 19873 19879
* 17872 1
+ 12437 348
= 19881 19882
+ 15062 5
* 19884 1
+ 15086 59
= 19885 19886
all 19887
spec 80 531 2795
spec 19888 142 19889
spec 19883 17 19890
subst 19861 19862 17868 19880 19891
subst 19853 1070 17870 17911 19855
subst 19797 19859 17868 19892 19893
subst 19858 19795 17868 19894 19855
+ 1 17743
= 19784 19896
refl 19790
law 19898
subst 19897 161 1397 9289 19899
subst 19794 17750 17915 17952 19900
subst 19794 17915 17868 17919 19901
subst 19794 17868 19795 19895 19902
subst 19794 19795 19791 19857 19903
mp 19792 19793 19904
intro 19905
mp 19788 19789 19906
intro 19907
mp 17549 2795 19908
intro 19909
gen 19910
mp 1074 2795 19911
intro 19912
dne 19913
mp 17540 2795 19914
intro 19915
gen 19916
mp 1077 2795 19917
intro 19918
dne 19919
intro 19920
gen 19921
gen 19922
gen 19923
gen 19924
mp 1138 19783 19925
intro 19926
spec 13952 1 2795
= 1104 1102
spec 13940 5 2795
+ 142 3671
= 1 19931
refl 1102
law 19933
subst 19932 1102 1104 2795 19934
mp 19929 19930 19935
intro 19936
mp 13942 19928 19937
intro 19938
mp 13954 2795 19939
intro 19940
gen 19941
mp 1107 2795 19942
intro 19943
dne 19944
mp 13945 2795 19945
intro 19946
gen 19947
mp 1110 2795 19948
intro 19949
dne 19950
intro 19951
gen 19952
gen 19953
gen 19954
mp 1124 19927 19955
intro 19956
= 1413 14966
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
= 14859 14974
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
imp 19970 89
= 17626 14983
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
+ 363 8691
+ 271 3178
= 19979 19980
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
* 363 148
+ 291 19988
= 19989 14983
imp 19990 89
all 19991
imp 19992 89
spec 19985 150 2795
* 291 150
+ 271 19995
* 291 25
+ 142 19997
= 19996 19998
spec 19991 25 2795
= 19989 1
+ 271 4583
+ 20002 446
+ 291 8500
+ 20004 12807
= 20005 1
+ 345 3559
+ 20007 446
+ 271 4624
+ 20009 12807
= 20010 1
+ 13957 3559
+ 271 12807
+ 20013 4624
= 20014 1
+ 14974 3559
+ 17681 4624
= 20017 1
+ 3328 142
+ 3517 20019
* 363 150
+ 345 20021
= 1 20022
= 20022 1
+ 3517 3328
+ 142 20025
+ 364 5220
+ 345 20027
= 20028 1
+ 142 3328
+ 3517 20030
+ 345 5220
+ 364 20032
+ 364 1
= 20033 20034
spec 9276 3328 9277
refl 20031
law 20037
subst 20035 20030 20019 20036 20038
+ 345 20034
+ 364 4146
= 20040 20041
spec 18753 3517 18754
spec 20042 3328 20043
subst 20029 20031 20020 20039 20044
= 20022 4146
= 20021 1
* 291 42
+ 5 127
* 363 20049
= 20050 1
+ 448 3559
+ 2199 4624
= 20053 1
+ 3517 3559
+ 364 4624
= 20056 20034
refl 20055
law 20058
subst 20057 3559 3328 12767 20059
+ 1 4624
= 20053 20061
spec 12750 1 12751
refl 20052
law 20064
subst 20062 448 3517 20063 20065
subst 20054 20055 20025 20060 20066
* 363 8
+ 2199 2201
= 20068 20069
* 415 8
+ 8691 3178
= 20071 20072
all 20073
spec 74 291 2795
spec 20074 1 20075
spec 20070 17 20076
subst 20051 20052 20025 20067 20077
= 20021 2201
spec 9316 1 9317
refl 19997
law 20081
subst 20079 25 42 20080 20082
subst 20047 20048 20025 20078 20083
refl 19998
law 20085
subst 20046 19997 20025 20084 20086
subst 20024 20026 20020 20045 20087
subst 20023 19998 20020 20088 20086
+ 3517 142
+ 20090 3328
+ 364 345
+ 20092 5220
= 20093 1
+ 20092 1
= 20095 20041
+ 5227 5
+ 20097 1
+ 5227 8
= 20098 20099
all 20100
spec 23 3517 2795
spec 20101 142 20102
spec 20096 3328 20103
subst 20094 20031 20020 20039 20104
+ 20090 3559
+ 20092 4624
= 20107 20095
refl 20106
law 20109
subst 20108 3559 3328 12767 20110
= 20017 20061
= 17681 1
+ 142 3517
spec 9276 3517 9277
= 17681 4146
refl 14974
law 20117
subst 20116 448 3517 20063 20118
subst 20113 20114 20090 20115 20119
refl 20016
law 20121
subst 20112 14974 20090 20120 20122
subst 20018 20106 20091 20111 20123
subst 20018 20091 20020 20105 20124
subst 20018 20020 19998 20089 20125
= 20014 20061
refl 20012
law 20128
subst 20127 13957 14974 2795 20129
subst 20015 20016 19998 20126 20130
+ 3328 345
+ 292 20132
= 1 20014
+ 292 345
+ 20135 3328
+ 5209 271
+ 20137 5220
= 20138 1
+ 345 3328
+ 292 20140
+ 271 5220
+ 5209 20142
+ 5209 1
= 20143 20144
+ 1 271
= 7058 20146
spec 15 345 2795
spec 20147 3328 20148
refl 20141
law 20150
subst 20145 20140 20132 20149 20151
+ 20137 1
+ 5209 7058
= 20153 20154
+ 18903 5
+ 20156 1
+ 18903 8
= 20157 20158
all 20159
spec 23 292 2795
spec 20160 345 20161
spec 20155 3328 20162
subst 20139 20141 20133 20152 20163
+ 20135 3559
+ 20137 4624
= 20166 20153
refl 20165
law 20168
subst 20167 3559 3328 12767 20169
= 20013 1
+ 345 292
spec 20147 292 20148
= 20013 7058
refl 13957
law 20175
subst 20174 446 292 12810 20176
subst 20171 20172 20135 20173 20177
subst 20127 13957 20135 20178 20129
subst 20015 20165 20136 20170 20179
subst 20015 20136 20133 20164 20180
subst 20134 20012 20133 20181 20129
+ 20132 292
+ 5220 271
+ 20184 5209
= 20185 1
+ 3328 20135
+ 5220 20144
+ 5220 1
+ 5209 20189
= 20188 20190
+ 3347 8
+ 3347 1
+ 5 20193
= 20192 20194
all 20195
spec 34 3328 2795
spec 20196 292 20197
spec 20191 345 20198
+ 3328 20172
+ 271 5209
+ 5220 20201
= 20202 20189
refl 20200
law 20204
subst 20203 20172 20135 20173 20205
+ 20184 1
+ 5220 7058
= 20207 20208
+ 3347 5
+ 20210 1
= 20211 20192
all 20212
spec 23 3328 2795
spec 20213 345 20214
spec 20209 292 20215
subst 20186 20200 20187 20206 20216
subst 20186 20187 20133 20199 20217
+ 20132 446
+ 20184 12807
= 20220 20207
refl 20219
law 20222
subst 20221 446 292 12810 20223
+ 1 12807
= 20010 20225
= 20009 1
= 20009 7058
refl 20007
law 20229
subst 20228 3559 3328 12767 20230
subst 20227 20140 20132 20149 20231
refl 20008
law 20233
subst 20226 20007 20132 20232 20234
subst 20011 20219 20183 20224 20235
subst 20011 20183 20133 20218 20236
subst 20011 20133 20012 20182 20237
subst 20011 20012 19998 20131 20238
= 20005 20225
refl 20003
law 20241
subst 20240 20002 20007 2795 20242
subst 20006 20008 19998 20239 20243
+ 15062 271
+ 292 20245
= 1 20005
+ 20245 292
* 142 363
+ 20249 291
+ 20250 5209
= 20251 1
+ 292 271
+ 15062 20253
+ 20249 20144
+ 20249 1
+ 5209 20256
= 20255 20257
* 345 415
+ 20259 8
+ 20259 1
+ 5 20261
= 20260 20262
all 20263
spec 34 15062 2795
spec 20264 292 20265
spec 20258 271 20266
+ 271 292
+ 15062 20268
+ 291 5209
+ 20249 20270
= 20271 20256
+ 1 291
= 15556 20273
spec 15 271 2795
spec 20274 292 20275
refl 20269
law 20277
subst 20272 20268 20253 20276 20278
+ 20250 1
+ 20249 15556
= 20280 20281
+ 20259 5
+ 20283 1
= 20284 20260
all 20285
spec 23 15062 2795
spec 20286 271 20287
spec 20282 292 20288
subst 20252 20269 20254 20279 20289
subst 20252 20254 20246 20267 20290
+ 20245 446
+ 20250 12807
= 20293 20280
refl 20292
law 20295
subst 20294 446 292 12810 20296
= 20004 1
+ 271 15062
spec 20274 15062 20275
= 20004 15556
spec 12750 127 12751
refl 20002
law 20303
subst 20301 4583 15062 20302 20304
subst 20298 20299 20245 20300 20305
subst 20240 20002 20245 20306 20242
subst 20006 20292 20248 20297 20307
subst 20006 20248 20246 20291 20308
subst 20247 20003 20246 20309 20242
+ 292 15062
+ 271 20311
+ 5209 20249
+ 291 20313
= 20314 1
+ 292 20299
+ 291 20249
+ 5209 20317
= 20318 20144
refl 20316
law 20320
subst 20319 20299 20245 20300 20321
+ 291 20144
+ 5209 15556
= 20323 20324
+ 363 8
+ 5 15569
= 20326 20327
all 20328
spec 34 271 2795
spec 20329 292 20330
spec 20325 15062 20331
subst 20315 20316 20246 20322 20332
= 19989 15556
= 19988 1
* 291 20049
* 363 18732
= 20337 1
+ 446 4583
+ 12807 8500
= 20340 1
+ 292 4583
+ 5209 8500
= 20343 20144
refl 20342
law 20345
subst 20344 4583 15062 20302 20346
+ 1 8500
= 20340 20348
refl 20339
law 20350
subst 20349 446 292 12810 20351
subst 20341 20342 20311 20347 20352
* 363 25
+ 12807 2201
= 20354 20355
spec 20074 5 20075
spec 20356 127 20357
subst 20338 20339 20311 20353 20358
= 19988 2201
spec 7680 5 7681
refl 19995
law 20362
subst 20360 150 20049 20361 20363
subst 20335 20336 20311 20359 20364
refl 19996
law 20366
subst 20334 19995 20311 20365 20367
subst 20001 20312 20246 20333 20368
subst 20001 20246 20003 20310 20369
subst 20001 20003 19998 20244 20370
mp 19999 20000 20371
intro 20372
mp 19993 19994 20373
intro 20374
mp 19987 2795 20375
intro 20376
gen 20377
mp 14977 2795 20378
intro 20379
dne 20380
mp 19978 2795 20381
intro 20382
gen 20383
mp 14980 2795 20384
intro 20385
dne 20386
mp 19971 2795 20387
intro 20388
gen 20389
mp 1074 2795 20390
intro 20391
dne 20392
mp 19964 2795 20393
intro 20394
gen 20395
mp 1077 2795 20396
intro 20397
dne 20398
intro 20399
intro 20400
gen 20401
gen 20402
gen 20403
gen 20404
mp 1100 19957 20405
intro 20406
imp 1209 89
all 20408
imp 20409 89
imp 1067 20410
all 20411
imp 1181 89
all 20413
imp 20414 89
ind 1067
spec 20413 51 2795
spec 561 1 2795
mp 561 20417 20418
intro 20419
mp 20415 20416 20420
imp 4797 89
all 20422
imp 20423 89
spec 20422 3519 2795
s 12731
+ 20426 1
= 20427 3352
imp 20428 89
all 20429
imp 20430 89
+ 3357 12731
= 17 20432
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
imp 20431 20437
imp 20438 89
imp 20439 89
imp 4773 20440
imp 20441 89
imp 20442 89
imp 270 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
imp 1243 20451
s 15062
+ 20453 1
= 20454 1035
imp 20455 89
all 20456
imp 20457 89
+ 1040 15062
= 17 20459
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
imp 20458 20464
imp 20465 89
imp 20466 89
imp 5864 20467
imp 20468 89
imp 20469 89
imp 270 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 445 20478
all 20479
spec 1063 17 2795
spec 20480 5 20481
spec 20452 1 20482
mp 344 20483 2795
mp 1060 20425 20484
intro 20485
mp 20424 2795 20486
intro 20487
gen 20488
mp 1066 2795 20489
intro 20490
dne 20491
intro 20492
gen 20493
mp 20412 20421 20494
gen 20495
mp 1069 20407 20496
intro 20497
+ 10016 1
= 20499 3352
imp 20500 89
all 20501
imp 20502 89
+ 3357 10015
= 17 20504
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
imp 20503 20509
imp 20510 89
imp 20511 89
imp 4773 20512
imp 20513 89
imp 20514 89
imp 270 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
s 12740
+ 20524 1
= 20525 2725
imp 20526 89
all 20527
imp 20528 89
+ 2730 12740
= 17 20530
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 20529 20535
imp 20536 89
imp 20537 89
imp 2721 20538
imp 20539 89
imp 20540 89
imp 270 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
= 7 674
imp 20550 89
all 20551
imp 20552 89
* 1 674
+ 20554 5
= 271 20555
imp 20556 89
all 20557
imp 20558 89
imp 20559 89
imp 20553 20560
imp 20561 89
imp 20562 290
imp 2718 20563
all 20564
all 20565
imp 20566 89
imp 20537 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
all 20573
imp 815 290
imp 3256 20575
all 20576
all 20577
imp 20578 89
imp 3859 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
= 415 957
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 955 20592
imp 20593 89
imp 20594 290
imp 275 20595
all 20596
all 20597
imp 20598 89
imp 332 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
all 20607
all 20608
spec 980 5 2795
spec 20609 1 20610
spec 978 315 20611
spec 20587 1397 20612
s 10007
+ 20614 1
= 20615 3263
imp 20616 89
all 20617
imp 20618 89
+ 3268 10007
= 17 20620
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
imp 20619 20625
imp 20626 89
imp 20627 89
imp 3847 20628
imp 20629 89
imp 20630 89
imp 270 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
* 291 415
s 20640
+ 20641 1
= 20642 3910
imp 20643 89
all 20644
imp 20645 89
+ 3915 20640
= 17 20647
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 20646 20652
imp 20653 89
imp 20654 89
imp 3907 20655
imp 20656 89
imp 20657 89
imp 270 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
= 127 263
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 261 20671
imp 20672 89
= 345 2176
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 2175 20678
imp 20679 89
imp 19235 20680
imp 3256 20681
all 20682
all 20683
= 127 20620
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
imp 20619 20689
imp 20690 89
imp 20691 89
imp 20684 20692
imp 20693 89
imp 20694 89
imp 20673 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
spec 20664 5 2795
spec 20698 1 2795
= 255 7390
imp 20703 89
all 20704
imp 20705 89
+ 19686 51
= 142 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20706 20712
imp 20713 89
= 249 1022
imp 20715 89
all 20716
imp 20717 89
= 249 3260
imp 20719 89
all 20720
imp 20721 89
* 51 142
s 20723
= 7 20724
imp 20725 89
all 20726
imp 20727 89
* 1 20724
+ 20729 5
= 345 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20728 20735
imp 20736 89
imp 20737 19679
imp 20722 20738
spec 20565 0 2795
spec 20739 51 20740
spec 489 345 2795
mp 20718 20741 20742
mp 20714 20743 2795
mp 270 2795 20744
= 5 291
imp 20746 89
* 295 345
s 20748
= 418 20749
imp 20750 89
all 20751
imp 20752 89
* 1 20749
+ 20754 416
= 271 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
imp 20753 20760
imp 20761 89
= 7807 2714
imp 20763 89
all 20764
imp 20765 89
= 2467 3252
imp 20767 89
all 20768
imp 20769 89
* 2466 271
s 20771
= 7 20772
imp 20773 89
all 20774
imp 20775 89
* 1 20772
+ 20777 5
= 291 20778
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 20776 20783
imp 20784 89
* 2466 142
s 20786
= 7 20787
imp 20788 89
all 20789
imp 20790 89
* 1 20787
+ 20792 5
= 345 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20791 20798
imp 20799 89
imp 20785 20800
imp 20770 20801
imp 964 20562
imp 3904 20803
all 20804
spec 20805 6 2795
spec 20802 5067 20806
= 2467 6
imp 20808 89
all 20809
imp 20810 89
imp 2935 20811
spec 190 6 2795
spec 20812 291 20813
mp 2653 20814 2795
mp 20766 20807 20815
* 315 271
s 20817
= 7 20818
imp 20819 89
all 20820
imp 20821 89
* 1 20818
+ 20823 5
= 291 20824
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
imp 20822 20829
imp 20830 89
= 2171 20772
imp 20832 89
all 20833
imp 20834 89
+ 20777 2169
= 291 20836
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
imp 20835 20841
imp 20842 89
imp 20831 20843
imp 14404 20844
* 295 291
s 20846
= 2862 20847
imp 20848 89
all 20849
imp 20850 89
* 1 20847
+ 20852 2860
= 363 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 20851 20858
imp 20859 89
imp 964 20860
imp 4013 20861
all 20862
spec 20863 5 2795
spec 20845 1 20864
mp 2653 20865 2795
all 20805
s 2859
= 184 20868
imp 20869 89
all 20870
imp 20871 89
imp 20872 997
all 20873
all 20874
= 316 3252
imp 20876 89
all 20877
imp 20878 89
imp 909 20831
imp 20879 20880
imp 20875 20881
s 3075
= 184 20883
imp 20884 89
all 20885
imp 20886 89
* 183 415
s 20888
= 7 20889
imp 20890 89
all 20891
imp 20892 89
* 1 20889
+ 20894 5
= 2168 20895
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 20893 20900
imp 20901 89
imp 20902 964
imp 20887 20903
all 20904
all 20905
imp 20562 964
imp 3904 20907
imp 20906 20908
all 20909
* 183 2168
s 20911
= 7 20912
imp 20913 89
all 20914
imp 20915 89
* 1 20912
+ 20917 5
= 2859 20918
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 20916 20923
imp 20924 89
imp 20925 996
imp 800 20926
all 20927
all 20928
imp 815 996
imp 1004 20930
imp 20929 20931
all 20932
all 20933
* 183 2859
s 20935
= 7 20936
imp 20937 89
all 20938
imp 20939 89
* 1 20936
+ 20941 5
= 3075 20942
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
imp 20940 20947
imp 20948 89
= 2168 808
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
imp 806 20954
imp 20955 89
imp 20949 20956
imp 800 20957
all 20958
all 20959
= 363 928
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
imp 926 20965
imp 20966 89
imp 20967 20902
imp 1004 20968
imp 20960 20969
all 20970
all 20971
all 20972
* 183 3075
s 20974
= 7 20975
imp 20976 89
all 20977
imp 20978 89
* 1 20975
+ 20980 5
= 3146 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20979 20986
imp 20987 89
imp 20988 815
imp 800 20989
all 20990
all 20991
imp 1011 20925
imp 1004 20993
imp 20992 20994
all 20995
all 20996
all 20997
all 20998
= 3199 989
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
imp 987 21004
imp 21005 89
imp 21006 815
imp 800 21007
all 21008
all 21009
= 3075 808
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
imp 806 21015
imp 21016 89
imp 1011 21017
imp 1004 21018
imp 21010 21019
all 21020
all 21021
all 21022
all 21023
all 21024
spec 1020 345 2795
spec 21025 142 21026
spec 20999 127 21027
spec 20973 17 21028
spec 20934 3260 21029
spec 20910 5 21030
spec 20882 1 21031
mp 20867 21032 2795
mp 2718 21033 2795
mp 290 21034 2795
mp 20562 20866 21035
mp 20762 20816 21036
intro 21037
= 25 363
imp 21039 89
all 21040
imp 21041 89
spec 4265 291 4266
spec 3801 291 3802
mp 2718 21044 2795
mp 21042 21043 21045
mp 20747 21046 2795
mp 2653 21038 21047
mp 430 2795 21048
intro 21049
s 12674
+ 21051 1
* 7873 142
s 21053
= 21052 21054
imp 21055 89
all 21056
imp 21057 89
* 1 21054
+ 21059 12674
= 345 21060
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 21058 21065
imp 21066 89
subst 1657 5 291 2795 3752
s 3252
* 21069 142
s 21070
= 2171 21071
imp 21072 89
all 21073
imp 21074 89
* 1 21071
+ 21076 2169
= 345 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 21075 21082
imp 21083 89
* 2714 127
s 21085
= 7 21086
imp 21087 89
all 21088
imp 21089 89
* 1 21086
+ 21091 5
= 142 21092
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
imp 21090 21097
imp 21098 89
= 4318 21086
imp 21100 89
all 21101
imp 21102 89
+ 21091 291
= 142 21104
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 21103 21109
imp 21110 89
+ 2714 1
* 3252 142
s 21113
= 21112 21114
imp 21115 89
all 21116
imp 21117 89
* 1 21114
+ 21119 363
= 345 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21118 21125
imp 21126 89
= 7 21114
imp 21128 89
all 21129
imp 21130 89
+ 21119 5
= 345 21132
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 21131 21137
imp 21138 89
imp 21139 5305
imp 21127 21140
* 3900 345
s 21142
= 184 21143
imp 21144 89
all 21145
imp 21146 89
* 1 21143
+ 21148 17
= 271 21149
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21147 21154
imp 21155 89
= 7 21143
imp 21157 89
all 21158
imp 21159 89
+ 21148 5
= 271 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 21160 21166
imp 21167 89
imp 21168 119
imp 21156 21169
all 21170
= 184 20818
imp 21172 89
all 21173
imp 21174 89
+ 20823 17
= 291 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21175 21181
imp 21182 89
imp 20831 119
imp 21183 21184
all 21185
all 21186
= 363 751
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
imp 749 21192
imp 21193 89
= 363 902
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 901 21199
imp 21200 89
imp 21201 119
imp 21194 21202
all 21203
all 21204
all 21205
spec 915 127 2795
spec 21206 17 21207
spec 21187 291 21208
spec 21171 271 21209
spec 21141 1 21210
* 2714 345
s 21212
= 4318 21213
imp 21214 89
all 21215
imp 21216 89
* 1 21213
+ 21218 291
= 271 21219
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21217 21224
imp 21225 89
= 21112 2714
imp 21227 89
all 21228
imp 21229 89
+ 3252 1
= 21231 3252
imp 21232 89
all 21233
imp 21234 89
* 3252 271
s 21236
= 7 21237
imp 21238 89
all 21239
imp 21240 89
* 1 21237
+ 21242 5
= 291 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21241 21248
imp 21249 89
imp 21250 21139
imp 21235 21251
spec 20805 291 2795
spec 21252 271 21253
spec 107 3260 2795
mp 21230 21254 21255
mp 21226 21256 2795
mp 21111 21211 21257
= 184 714
imp 21259 89
all 21260
imp 21261 89
* 1 714
+ 21263 17
= 345 21264
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
imp 21262 21269
imp 21270 89
subst 21271 5 291 2795 2795
mp 21099 21258 21272
subst 21084 271 1 21273 2795
subst 21067 291 5 21068 21274
mp 430 2795 21275
intro 21276
mp 20747 21050 21277
intro 21278
dne 21279
intro 21280
intro 21281
gen 21282
gen 21283
mp 2721 2795 21284
mp 20537 21285 2795
intro 21286
mp 20540 20745 21287
intro 21288
mp 20543 20702 21289
intro 21290
mp 20700 20701 21291
intro 21292
intro 21293
mp 20566 2795 2795
intro 21295
intro 21296
mp 20568 2795 21297
intro 21298
dne 21299
mp 20566 21294 21300
intro 21301
mp 20537 2795 2795
intro 21303
intro 21304
mp 20568 2795 21305
intro 21306
dne 21307
mp 20537 21302 21308
intro 21309
mp 20569 21310 2795
mp 20666 2795 21311
intro 21312
gen 21313
mp 20571 2795 21314
intro 21315
dne 21316
mp 20639 2795 21317
intro 21318
gen 21319
mp 20574 20613 21320
intro 21321
dne 21322
intro 21323
mp 332 2795 2795
intro 21325
intro 21326
mp 334 2795 21327
intro 21328
dne 21329
mp 332 21324 21330
intro 21331
mp 314 2795 2795
intro 21333
intro 21334
mp 334 2795 21335
intro 21336
dne 21337
mp 314 21332 21338
intro 21339
mp 335 2795 2795
intro 21341
intro 21342
mp 337 2795 21343
intro 21344
dne 21345
mp 335 21340 21346
intro 21347
mp 337 2795 19631
intro 21349
dne 21350
mp 270 21348 21351
intro 21352
mp 338 21353 2795
mp 20549 2795 21354
intro 21355
gen 21356
mp 340 2795 21357
intro 21358
dne 21359
mp 20523 2795 21360
intro 21361
gen 21362
mp 343 2795 21363
intro 21364
dne 21365
intro 21366
gen 21367
gen 21368
gen 21369
mp 1064 20498 21370
intro 21371
* 315 291
s 21373
= 7 21374
imp 21375 89
all 21376
imp 21377 89
* 1 21374
+ 21379 5
= 363 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21378 21385
imp 21386 89
imp 21387 89
all 21388
imp 996 89
all 21390
imp 21391 89
= 2168 283
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 281 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
all 21402
spec 635 271 2795
spec 21403 345 21404
spec 21392 5 21405
= 184 21374
imp 21407 89
all 21408
imp 21409 89
+ 21379 17
= 363 21411
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
imp 21410 21416
imp 21417 89
* 317 363
s 21419
= 7 21420
imp 21421 89
all 21422
imp 21423 89
* 1 21420
+ 21425 5
= 415 21426
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
imp 21424 21431
imp 21432 89
* 317 271
s 21434
= 184 21435
imp 21436 89
all 21437
imp 21438 89
* 1 21435
+ 21440 17
= 291 21441
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
imp 21439 21446
imp 21447 89
= 7 21435
imp 21449 89
all 21450
imp 21451 89
+ 21440 5
= 291 21453
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 21452 21458
imp 21459 89
imp 21460 119
imp 21448 21461
* 849 291
s 21463
= 184 21464
imp 21465 89
all 21466
imp 21467 89
* 1 21464
+ 21469 17
= 363 21470
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
imp 21468 21475
imp 21476 89
= 7 21464
imp 21478 89
all 21479
imp 21480 89
+ 21469 5
= 363 21482
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
imp 21481 21487
imp 21488 89
imp 21489 119
imp 21477 21490
all 21491
* 315 363
s 21493
= 184 21494
imp 21495 89
all 21496
imp 21497 89
* 1 21494
+ 21499 17
= 415 21500
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
imp 21498 21505
imp 21506 89
= 7 21494
imp 21508 89
all 21509
imp 21510 89
+ 21499 5
= 415 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21511 21517
imp 21518 89
imp 21519 119
imp 21507 21520
all 21521
all 21522
= 2168 751
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 749 21528
imp 21529 89
= 2168 902
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 901 21535
imp 21536 89
imp 21537 119
imp 21530 21538
all 21539
all 21540
all 21541
spec 915 345 2795
spec 21542 142 21543
spec 21523 17 21544
spec 21492 1 21545
spec 21462 5 21546
= 848 345
imp 21548 89
all 21549
imp 21550 89
imp 21433 21460
imp 21551 21552
imp 275 20903
all 21554
spec 21555 17 2795
spec 21553 1 21556
mp 7204 21557 2795
mp 21387 21558 2795
mp 19353 21547 21559
mp 19519 21560 2795
subst 21433 1 5 21561 2795
mp 21418 2795 21562
intro 21563
gen 21564
mp 21389 21406 21565
intro 21566
dne 21567
intro 21568
intro 21569
intro 21570
gen 21571
gen 21572
gen 21573
gen 21574
gen 21575
gen 21576
gen 21577
mp 1021 21372 21578
intro 21579
imp 661 602
imp 253 21581
all 21582
+ 345 17
+ 21584 1
= 21585 5
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 21583 21590
imp 21591 89
imp 21592 89
imp 253 21593
imp 21594 89
imp 21595 89
all 21596
+ 271 127
+ 21598 1
= 21599 5
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 605 21604
imp 21605 89
imp 21606 89
imp 253 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
spec 615 128 2795
spec 21612 5 21613
imp 996 290
imp 1213 21615
all 21616
all 21617
imp 21618 89
imp 1267 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 964 935
imp 275 21628
all 21629
all 21630
imp 21631 89
all 21632
= 8 345
imp 21634 89
all 21635
imp 21636 89
imp 21637 602
imp 253 21638
all 21639
imp 996 935
imp 1213 21641
all 21642
all 21643
imp 21644 89
all 21645
imp 21646 89
imp 16206 21647
imp 21640 21648
imp 253 21649
= 15556 5
imp 21651 89
all 21652
imp 21653 89
imp 20902 935
imp 800 21655
all 21656
all 21657
imp 21658 89
all 21659
imp 21660 89
imp 21654 21661
imp 605 21662
imp 253 21663
all 21664
= 2859 808
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
imp 806 21670
imp 21671 89
imp 21672 935
imp 800 21673
all 21674
all 21675
imp 21676 89
all 21677
imp 21678 89
imp 19398 21679
imp 605 21680
imp 253 21681
all 21682
all 21683
spec 948 142 2795
spec 21684 127 21685
spec 21665 17 21686
spec 21650 1 21687
mp 253 21688 2795
mp 21583 21689 2795
= 4146 21584
imp 21691 89
all 21692
imp 21693 89
= 7058 21598
imp 21695 89
all 21696
imp 21697 89
imp 21603 16206
imp 21698 21699
= 15556 17
imp 21701 89
all 21702
imp 21703 89
imp 123 21654
imp 21704 21705
all 21706
spec 140 142 2795
spec 21707 15242 21708
spec 21700 1 21709
= 15242 15242
spec 21692 5 2795
refl 15242
law 21713
mp 21711 21712 21714
intro 21715
mp 21694 21710 21716
mp 21589 21717 2795
mp 8400 21690 21718
imp 20902 290
imp 2653 21720
all 21721
all 21722
imp 21723 89
imp 8542 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
s 7441
= 848 21733
imp 21734 89
all 21735
imp 21736 89
* 1 21733
+ 21738 142
= 5 21739
imp 21740 89
all 21741
imp 21742 89
imp 21743 89
imp 21737 21744
imp 21745 89
= 142 20555
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 20553 21751
imp 21752 89
= 127 20555
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 20553 21758
imp 21759 89
imp 21753 21760
imp 1213 21761
all 21762
all 21763
imp 21764 89
imp 21746 21765
imp 21766 89
imp 21767 89
all 21768
imp 21637 709
imp 253 21770
all 21771
imp 16210 786
imp 253 21773
all 21774
* 1022 142
s 21776
= 184 21777
imp 21778 89
all 21779
imp 21780 89
* 1 21777
+ 21782 17
= 5 21783
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
imp 21781 21788
imp 21789 89
= 345 808
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
imp 806 21795
imp 21796 89
imp 21797 822
imp 2653 21798
all 21799
all 21800
imp 21801 89
imp 21790 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 598 21807
imp 21775 21808
imp 782 21809
imp 598 665
imp 253 21811
all 21812
= 5 19512
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
imp 19511 21818
imp 21819 89
= 271 957
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 955 21825
imp 21826 89
= 127 957
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 955 21832
imp 21833 89
imp 21827 21834
imp 800 21835
all 21836
all 21837
imp 21838 89
imp 21820 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 661 21844
imp 21813 21845
imp 657 21846
all 21847
spec 838 1 2795
spec 837 5 21849
spec 21848 127 21850
spec 21810 17 21851
mp 566 21852 2795
mp 21772 21853 2795
= 21599 17
imp 21855 89
all 21856
imp 21857 89
= 128 21598
imp 21859 89
all 21860
imp 21861 89
+ 291 142
= 143 21863
imp 21864 89
all 21865
imp 21866 89
+ 21863 1
= 21868 5
imp 21869 89
all 21870
imp 21871 89
imp 21872 920
imp 21867 21873
spec 8403 21584 8404
spec 21874 5 21875
+ 17 345
= 21877 21584
spec 21860 345 2795
spec 9316 345 9317
mp 21878 21879 21880
intro 21881
mp 21862 21876 21882
mp 21858 21883 2795
mp 132 21854 21884
imp 20925 290
imp 4154 21886
all 21887
all 21888
imp 21889 89
imp 8880 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
spec 21896 1 2795
imp 996 21760
imp 1213 21900
all 21901
all 21902
imp 21903 89
imp 21746 21904
imp 21905 89
spec 21727 17 2795
mp 21746 2795 2795
= 345 20824
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 20822 21913
imp 21914 89
= 142 20824
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
imp 20822 21920
imp 21921 89
imp 21915 21922
imp 14384 21923
= 345 957
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 955 21929
imp 21930 89
imp 21827 21931
imp 4154 21932
all 21933
spec 21934 5 2795
spec 21924 1 21935
mp 1213 21936 2795
* 315 415
s 21938
= 7 21939
imp 21940 89
all 21941
imp 21942 89
* 1 21939
+ 21944 5
= 2168 21945
imp 21946 89
all 21947
imp 21948 89
imp 21949 89
imp 21943 21950
imp 21951 89
imp 21952 21915
imp 14384 21953
imp 20925 21827
imp 4154 21955
all 21956
spec 21957 5 2795
spec 21954 1 21958
mp 1213 21959 2795
mp 996 21960 2795
mp 21753 21937 21961
intro 21962
intro 21963
gen 21964
gen 21965
mp 21903 21908 21966
intro 21967
mp 21906 21907 21968
intro 21969
mp 21729 21899 21970
intro 21971
intro 21972
mp 21764 2795 2795
intro 21974
intro 21975
mp 21766 2795 21976
intro 21977
dne 21978
mp 21764 21973 21979
intro 21980
intro 21908
intro 21982
mp 21766 2795 21983
intro 21984
dne 21985
mp 21746 21981 21986
intro 21987
mp 21767 21988 2795
mp 21898 2795 21989
intro 21990
gen 21991
mp 21769 21885 21992
intro 21993
dne 21994
mp 21732 2795 21995
intro 21996
gen 21997
mp 21633 21719 21998
intro 21999
dne 22000
intro 22001
mp 21589 2795 2795
intro 22003
intro 22004
mp 21591 2795 22005
intro 22006
dne 22007
mp 21589 22002 22008
intro 22009
mp 21583 2795 2795
intro 22011
intro 22012
mp 21591 2795 22013
intro 22014
dne 22015
mp 21583 22010 22016
intro 22017
mp 21592 2795 2795
intro 22019
intro 22020
mp 21594 2795 22021
intro 22022
dne 22023
mp 21592 22018 22024
intro 22025
mp 21594 2795 9535
intro 22027
dne 22028
mp 253 22026 22029
intro 22030
mp 21595 22031 2795
mp 21627 2795 22032
intro 22033
gen 22034
mp 21597 21614 22035
intro 22036
dne 22037
gen 22038
gen 22039
gen 22040
gen 22041
mp 981 21580 22042
intro 22043
imp 964 21760
imp 1804 22045
all 22046
all 22047
imp 22048 89
all 22049
imp 22050 89
imp 598 22051
all 22052
spec 22052 5 2795
mp 6932 22054 6974
intro 22055
= 184 317
imp 22057 89
all 22058
imp 22059 89
imp 22060 22045
all 22061
all 22062
imp 22063 89
all 22064
imp 22065 89
imp 512 22066
imp 22052 22067
all 22068
= 2 17
imp 22070 89
all 22071
imp 22072 89
imp 530 936
all 22074
all 22075
imp 22076 89
all 22077
imp 22078 89
imp 22073 22079
ind 22052
= 0 283
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 281 22086
imp 22087 89
imp 20562 22088
imp 530 22089
all 22090
all 22091
spec 22077 0 2795
= 316 0
imp 22094 89
all 22095
imp 22096 89
imp 112 2935
imp 22097 22098
spec 6771 0 6772
spec 22099 5 22100
mp 530 22101 2795
spec 112 5 2795
mp 22073 22102 22103
mp 7261 7262 22104
intro 22105
dne 22106
intro 22107
intro 22108
gen 22109
gen 22110
mp 22092 22093 22111
intro 22112
intro 22113
mp 22080 22081 22114
mp 598 2795 2795
= 184 849
imp 22117 89
all 22118
imp 22119 89
imp 996 822
imp 22120 22121
all 22122
all 22123
imp 22124 89
all 22125
imp 22126 89
imp 20831 89
all 22128
imp 964 89
all 22130
imp 22131 89
= 415 283
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
imp 281 22137
imp 22138 89
imp 22139 89
all 22140
imp 22141 89
all 22142
spec 635 345 2795
spec 22143 142 22144
spec 22132 5 22145
imp 20902 21834
imp 1026 22147
all 22148
all 22149
imp 22150 89
all 22151
imp 22152 89
* 317 345
s 22154
= 184 22155
imp 22156 89
all 22157
imp 22158 89
* 1 22155
+ 22160 17
= 5 22161
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
imp 22159 22166
imp 22167 89
imp 21931 21834
imp 275 22169
all 22170
all 22171
imp 22172 89
imp 22168 22173
imp 22174 89
imp 22175 89
all 22176
imp 21637 1871
imp 253 22178
all 22179
* 849 271
s 22181
= 184 22182
imp 22183 89
all 22184
imp 22185 89
* 1 22182
+ 22187 17
= 5 22188
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 22186 22193
imp 22194 89
= 271 989
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 987 22200
imp 22201 89
= 127 989
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
imp 987 22207
imp 22208 89
imp 22202 22209
imp 1213 22210
all 22211
all 22212
imp 22213 89
imp 22195 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 21637 22219
imp 22180 22220
imp 12324 22221
imp 598 5929
imp 253 22223
all 22224
= 5 21411
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 21410 22230
imp 22231 89
= 291 20895
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 20893 22237
imp 22238 89
= 127 20895
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
imp 20893 22244
imp 22245 89
imp 22239 22246
imp 800 22247
all 22248
all 22249
imp 22250 89
imp 22232 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 16210 22256
imp 22225 22257
imp 12348 22258
all 22259
= 363 808
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 806 22265
imp 22266 89
imp 22267 822
imp 800 22268
all 22269
all 22270
imp 22271 89
imp 796 22272
imp 22273 89
imp 22274 89
all 22275
imp 22276 89
imp 598 22277
imp 789 22278
imp 782 22279
all 22280
all 22281
spec 838 5 2795
spec 22282 127 22283
spec 22260 17 22284
spec 22222 1 22285
mp 657 22286 2795
imp 5093 1871
imp 253 22288
spec 22289 1 2795
mp 253 22290 2795
= 143 271
imp 22292 89
all 22293
imp 22294 89
imp 8400 123
imp 13716 22296
spec 140 1 2795
spec 139 127 22298
spec 22297 345 22299
mp 661 22300 2795
mp 22295 22301 2795
mp 16210 22291 22302
intro 22303
intro 22304
gen 22305
mp 668 22287 22306
= 15556 142
imp 22308 89
all 22309
imp 22310 89
imp 19398 123
imp 21042 22312
spec 139 271 22298
spec 22313 127 22314
* 317 291
s 22316
= 7 22317
imp 22318 89
all 22319
imp 22320 89
* 1 22317
+ 22322 5
= 363 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22321 22328
imp 22329 89
imp 22330 5101
imp 996 5115
all 22332
= 8 2168
imp 22334 89
all 22335
imp 22336 89
imp 21399 22337
all 22338
all 22339
spec 843 271 2795
spec 22340 345 22341
spec 22333 17 22342
spec 22331 1 22343
mp 20831 22344 2795
mp 5093 22315 22345
mp 22311 22346 2795
mp 661 22307 22347
imp 20925 22209
imp 3343 22349
all 22350
all 22351
imp 22352 89
all 22353
imp 22354 89
spec 22353 1 2795
= 5 345
imp 22357 89
= 316 291
imp 22359 89
all 22360
imp 22361 89
= 271 21512
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
imp 21511 22367
imp 22368 89
= 142 21512
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
imp 21511 22374
imp 22375 89
imp 22369 22376
imp 22362 22377
= 345 20895
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
imp 20893 22383
imp 22384 89
imp 22239 22385
imp 2653 22386
all 22387
spec 22388 5 2795
spec 22378 1 22389
mp 275 22390 2795
* 315 2168
s 22392
= 7 22393
imp 22394 89
all 22395
imp 22396 89
* 1 22393
+ 22398 5
= 2859 22399
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 22397 22404
imp 22405 89
imp 22406 22369
imp 22362 22407
imp 20949 22239
imp 2653 22409
all 22410
spec 22411 5 2795
spec 22408 1 22412
mp 275 22413 2795
mp 20902 22414 2795
mp 21931 22391 22415
intro 22416
spec 4265 345 4266
mp 1026 4257 2795
mp 4048 22418 22419
mp 22358 22420 2795
mp 275 22417 22421
mp 21834 2795 22422
intro 22423
* 6 363
s 22425
= 184 22426
imp 22427 89
all 22428
imp 22429 89
* 1 22426
+ 22431 17
= 142 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 22430 22437
imp 22438 89
subst 1657 5 345 2795 3752
* 1022 415
s 22441
= 7 22442
imp 22443 89
all 22444
imp 22445 89
* 1 22442
+ 22447 5
= 2168 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22446 22453
imp 22454 89
* 3260 363
s 22456
= 7 22457
imp 22458 89
all 22459
imp 22460 89
* 1 22457
+ 22462 5
= 142 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 22461 22468
imp 22469 89
= 848 22442
imp 22471 89
all 22472
imp 22473 89
+ 22447 142
= 2168 22475
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
imp 22474 22480
imp 22481 89
* 3260 2168
s 22483
= 2722 22484
imp 22485 89
all 22486
imp 22487 89
* 1 22484
+ 22489 345
= 2859 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22488 22495
imp 22496 89
= 7 22484
imp 22498 89
all 22499
imp 22500 89
+ 22489 5
= 2859 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22501 22507
imp 22508 89
imp 22509 4907
imp 22497 22510
* 2714 2859
s 22512
= 184 22513
imp 22514 89
all 22515
imp 22516 89
* 1 22513
+ 22518 17
= 3075 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22517 22524
imp 22525 89
= 7 22513
imp 22527 89
all 22528
imp 22529 89
+ 22518 5
= 3075 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
imp 22530 22536
imp 22537 89
imp 22538 119
imp 22526 22539
all 22540
* 315 3075
s 22542
= 184 22543
imp 22544 89
all 22545
imp 22546 89
* 1 22543
+ 22548 17
= 3146 22549
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 22547 22554
imp 22555 89
= 7 22543
imp 22557 89
all 22558
imp 22559 89
+ 22548 5
= 3146 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22560 22566
imp 22567 89
imp 22568 119
imp 22556 22569
all 22570
all 22571
= 3199 751
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 749 22577
imp 22578 89
= 3199 902
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
imp 901 22584
imp 22585 89
imp 22586 119
imp 22579 22587
all 22588
all 22589
all 22590
spec 915 415 2795
spec 22591 363 22592
spec 22572 345 22593
spec 22541 127 22594
spec 22511 1 22595
mp 22482 22596 2795
mp 22455 22597 2795
subst 22470 127 1 22598 2795
intro 22599
* 6 2168
s 22601
= 184 22602
imp 22603 89
all 22604
imp 22605 89
* 1 22602
+ 22607 17
= 2859 22608
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 22606 22613
imp 22614 89
refl 345
law 22616
subst 5930 345 5 22440 22617
subst 22615 5 345 22618 2795
mp 22455 22600 22619
subst 22439 345 5 22440 22620
mp 21834 2795 22621
intro 22622
mp 22358 22424 22623
intro 22624
dne 22625
intro 22626
intro 22627
gen 22628
gen 22629
mp 22150 22356 22630
intro 22631
intro 22632
mp 22172 2795 2795
intro 22634
intro 22635
mp 22174 2795 22636
intro 22637
dne 22638
mp 22172 22633 22639
intro 22640
mp 22168 2795 2795
intro 22642
intro 22643
mp 22174 2795 22644
intro 22645
dne 22646
mp 22168 22641 22647
intro 22648
mp 22175 22649 2795
mp 22355 2795 22650
intro 22651
gen 22652
mp 22177 22348 22653
intro 22654
dne 22655
mp 22153 2795 22656
intro 22657
gen 22658
mp 22129 22146 22659
intro 22660
dne 22661
mp 22127 2795 22662
intro 22663
gen 22664
mp 22050 22116 22665
intro 22666
dne 22667
intro 22668
imp 201 123
imp 7931 22670
spec 139 208 22298
spec 22671 17 22672
spec 117 1 2795
mp 117 22673 22674
mp 512 22675 2795
mp 598 22669 22676
intro 22677
intro 22678
gen 22679
mp 22069 22115 22680
mp 22053 22056 22681
intro 22682
intro 22683
intro 22684
gen 22685
gen 22686
gen 22687
gen 22688
mp 949 22044 22689
intro 22690
+ 759 5
= 22692 345
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
imp 901 22697
imp 22698 89
+ 759 17
= 22700 345
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 749 22705
imp 22706 89
= 316 22155
imp 22708 89
all 22709
imp 22710 89
* 22155 1
+ 22712 127
= 22713 271
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
= 7 22155
imp 22721 89
all 22722
imp 22723 89
+ 22712 5
= 22725 271
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 22724 22730
imp 22731 89
imp 22732 1552
imp 22720 22733
* 22182 1
+ 22735 17
= 22736 291
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 22186 22741
imp 22742 89
= 7 22182
imp 22744 89
all 22745
imp 22746 89
+ 22735 5
= 22748 291
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 22747 22753
imp 22754 89
imp 22755 119
imp 22743 22756
all 22757
= 872 363
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 871 22763
imp 22764 89
= 496 363
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
imp 494 22770
imp 22771 89
imp 22772 119
imp 22765 22773
all 22774
all 22775
spec 891 142 2795
spec 22776 276 22777
spec 22758 5 22778
spec 22734 1 22779
+ 22160 5
= 271 22781
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
imp 22724 22786
imp 22787 89
imp 22788 22732
* 802 1
+ 22790 5
= 22791 291
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
imp 806 22796
imp 22797 89
imp 815 22798
all 22799
= 363 283
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
imp 281 22805
imp 22806 89
= 618 363
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
imp 281 22812
imp 22813 89
imp 22807 22814
all 22815
all 22816
spec 896 142 2795
spec 22817 127 22818
spec 22800 17 22819
spec 22789 5 22820
mp 758 22821 2795
mp 22707 22780 22822
spec 22789 1 22820
mp 909 22824 2795
mp 22699 22823 22825
intro 22826
intro 22827
gen 22828
gen 22829
gen 22830
gen 22831
gen 22832
mp 916 22691 22833
intro 22834
mp 281 2795 2795
intro 22836
intro 22837
mp 289 2795 22838
intro 22839
dne 22840
mp 281 2795 22841
mp 287 2795 2795
intro 22843
intro 22844
mp 289 2795 22845
intro 22846
dne 22847
spec 22702 1 2795
* 717 5
+ 22850 17
= 22851 1
subst 2707 142 283 2795 16332
= 22851 42
= 759 750
spec 66 277 2795
spec 22855 1 22856
refl 618
law 22858
subst 22854 617 282 22857 22859
subst 22852 283 142 22853 22860
mp 619 22849 22861
intro 22862
mp 22704 2795 22863
intro 22864
gen 22865
mp 286 22848 22866
intro 22867
dne 22868
mp 622 22842 22869
intro 22870
intro 22871
gen 22872
gen 22873
gen 22874
gen 22875
mp 897 22835 22876
intro 22877
imp 858 89
all 22879
+ 318 17
= 854 22881
= 7679 9315
imp 22883 16074
spec 16325 17 16326
spec 22884 318 22885
+ 6661 142
= 22887 1
* 849 1
+ 22889 127
+ 6661 127
= 22890 22891
= 316 849
imp 22893 89
all 22894
imp 22895 89
= 848 1022
imp 22897 89
all 22898
imp 22899 89
+ 1217 127
= 22901 271
+ 22889 142
= 22903 271
imp 22904 219
imp 22902 22905
imp 22900 22906
= 2722 3260
imp 22908 89
all 22909
imp 22910 89
+ 2657 142
= 22912 291
* 1022 1
+ 22914 345
= 22915 291
imp 22916 219
imp 22913 22917
imp 22911 22918
all 22919
= 4017 2714
imp 22921 89
all 22922
imp 22923 89
+ 4158 345
= 22925 363
* 3260 1
+ 22927 17
= 22928 363
imp 22929 219
imp 22926 22930
imp 22924 22931
all 22932
all 22933
= 848 3252
imp 22935 89
all 22936
imp 22937 89
+ 4018 127
= 22939 415
* 2714 1
+ 22941 17
= 22942 415
imp 22943 219
imp 22940 22944
imp 22938 22945
all 22946
all 22947
all 22948
all 16256
spec 866 345 2795
spec 22950 142 22951
spec 22949 17 22952
spec 22934 127 22953
spec 22920 1 22954
spec 22907 5 22955
mp 22896 22956 2795
mp 858 22957 2795
mp 855 22958 2795
mp 123 8317 22959
= 2722 1022
imp 22961 89
all 22962
imp 22963 89
= 22887 271
= 22890 271
imp 22966 598
imp 22965 22967
imp 22964 22968
= 4017 3260
imp 22970 89
all 22971
imp 22972 89
+ 2657 345
= 22974 291
+ 22914 142
= 22976 291
imp 22977 219
imp 22975 22978
imp 22973 22979
all 22980
= 4318 2714
imp 22982 89
all 22983
imp 22984 89
+ 4158 271
= 22986 363
imp 22987 22930
imp 22985 22988
all 22989
all 22990
spec 22949 127 22952
spec 22991 17 22992
spec 22981 5 22993
spec 22969 1 22994
mp 853 22995 2795
mp 855 22996 2795
mp 858 22997 2795
mp 219 22960 22998
subst 1657 5 1 22999 3752
subst 2378 1 5 23000 3758
refl 22881
law 23002
subst 22892 5 1 23001 23003
= 1 22901
refl 857
law 23006
subst 23005 857 345 2795 23007
subst 5081 857 22881 23004 23008
subst 22888 345 22881 23009 2795
mp 22882 22886 23010
mp 16068 2795 23011
intro 23012
gen 23013
mp 22880 2795 23014
intro 23015
dne 23016
mp 37 2795 23017
intro 23018
gen 23019
mp 875 2795 23020
intro 23021
dne 23022
intro 23023
mp 883 2795 2795
intro 23025
intro 23026
mp 885 2795 23027
intro 23028
dne 23029
mp 883 23024 23030
intro 23031
mp 494 2795 2795
intro 23033
intro 23034
mp 885 2795 23035
intro 23036
dne 23037
mp 494 23032 23038
intro 23039
mp 886 23040 2795
intro 23041
mp 876 2795 2795
intro 23043
intro 23044
mp 878 2795 23045
intro 23046
dne 23047
mp 876 23042 23048
intro 23049
mp 871 2795 2795
intro 23051
intro 23052
mp 878 2795 23053
intro 23054
dne 23055
mp 871 23050 23056
intro 23057
mp 879 23058 2795
intro 23059
intro 23060
gen 23061
gen 23062
gen 23063
gen 23064
mp 892 22878 23065
intro 23066
s 22887
+ 23068 1
= 23069 22887
imp 23070 89
all 23071
imp 23072 89
spec 196 854 2795
+ 22901 1
= 23075 22887
imp 23076 89
all 23077
imp 23078 89
= 23069 22901
imp 23080 89
all 23081
imp 23082 89
+ 19557 345
s 23084
+ 23085 1
+ 6674 142
= 23086 23087
imp 23088 89
all 23089
imp 23090 89
+ 23087 1
= 23092 5
imp 23093 89
all 23094
imp 23095 89
= 23086 5
imp 23097 89
all 23098
imp 23099 89
imp 23096 23100
imp 23091 23101
* 3260 142
+ 23103 271
s 23104
+ 23105 1
= 23106 17
imp 23107 89
all 23108
imp 23109 89
= 23106 5
imp 23111 89
all 23112
imp 23113 89
imp 123 23114
imp 23110 23115
all 23116
s 854
spec 140 23118 2795
spec 23117 857 23119
spec 23102 854 23120
+ 6661 849
+ 23122 1
= 23123 22901
imp 23124 89
all 23125
imp 23126 89
= 23069 23122
imp 23128 89
all 23129
imp 23130 89
+ 19557 1022
= 23086 23132
imp 23133 89
all 23134
imp 23135 89
+ 23132 1
= 23137 5
imp 23138 89
all 23139
imp 23140 89
imp 23141 23100
imp 23136 23142
+ 318 317
spec 23117 23144 23119
spec 23143 857 23145
+ 6661 317
+ 23147 1
= 23148 23122
imp 23149 89
all 23150
imp 23151 89
= 23069 23147
imp 23153 89
all 23154
imp 23155 89
+ 19557 849
= 23086 23157
imp 23158 89
all 23159
imp 23160 89
+ 23157 1
= 23162 5
imp 23163 89
all 23164
imp 23165 89
imp 23166 23100
imp 23161 23167
+ 318 315
spec 23117 23169 23119
spec 23168 23144 23170
= 23118 23169
= 23068 1
imp 23173 23100
spec 125 23118 2795
spec 23174 23169 23175
= 1 23147
addS 318 127
law 23178
refl 23169
law 23180
subst 23177 23169 23118 23179 23181
mp 23172 23176 23182
mp 23156 23171 23183
= 6662 6661
imp 23185 89
all 23186
imp 23187 89
+ 19557 1
= 23189 19557
imp 23190 89
all 23191
imp 23192 89
+ 19557 5
= 23162 23194
imp 23195 89
all 23196
imp 23197 89
imp 6593 23198
imp 23193 23199
+ 23103 1
= 23201 23103
imp 23202 89
all 23203
imp 23204 89
+ 23103 17
+ 23206 1
+ 23103 5
= 23207 23208
imp 23209 89
all 23210
imp 23211 89
imp 123 23212
imp 23205 23213
all 23214
+ 21212 1
= 23216 127
imp 23217 89
all 23218
imp 23219 89
+ 21212 17
+ 23221 1
= 23222 150
imp 23223 89
all 23224
imp 23225 89
imp 123 23226
imp 23220 23227
all 23228
all 23229
spec 159 318 2795
spec 23230 318 23231
spec 23215 315 23232
spec 23200 317 23233
spec 107 318 2795
mp 23188 23234 23235
mp 853 23236 2795
mp 23152 23184 23237
mp 23131 23146 23238
+ 1217 1
= 23240 22901
imp 23241 89
all 23242
imp 23243 89
= 23123 1217
imp 23245 89
all 23246
imp 23247 89
= 23137 6674
imp 23249 89
all 23250
imp 23251 89
= 6675 5
imp 23253 89
all 23254
imp 23255 89
imp 23256 23141
imp 23252 23257
+ 23103 3260
+ 23259 1
= 23260 17
imp 23261 89
all 23262
imp 23263 89
= 23260 5
imp 23265 89
all 23266
imp 23267 89
imp 123 23268
imp 23264 23269
all 23270
spec 140 23144 2795
spec 23271 856 23272
spec 23258 857 23273
* 849 183
+ 23275 1
= 23276 1217
imp 23277 89
all 23278
imp 23279 89
= 23123 23275
imp 23281 89
all 23282
imp 23283 89
* 1022 315
= 23137 23285
imp 23286 89
all 23287
imp 23288 89
+ 23285 1
= 23290 5
imp 23291 89
all 23292
imp 23293 89
imp 23294 23141
imp 23289 23295
* 317 6
spec 23271 23297 23272
spec 23296 856 23298
= 23144 23297
= 23122 1
imp 23301 23141
spec 125 23144 2795
spec 23302 23297 23303
= 1 23275
mulS 317 5
law 23306
refl 23297
law 23308
subst 23305 23297 23144 23307 23309
mp 23300 23304 23310
mp 23284 23299 23311
= 23290 2657
imp 23313 89
all 23314
imp 23315 89
imp 2935 23316
imp 19556 23317
= 4318 3260
imp 23319 89
all 23320
imp 23321 89
= 7746 4158
imp 23323 89
all 23324
imp 23325 89
imp 123 23326
imp 23322 23327
all 23328
= 21112 127
imp 23330 89
all 23331
imp 23332 89
* 2714 17
+ 23334 1
= 23335 163
imp 23336 89
all 23337
imp 23338 89
imp 123 23339
imp 23333 23340
all 23341
all 23342
spec 172 317 2795
spec 23343 317 23344
spec 23329 6 23345
spec 23318 1 23346
mp 19552 23347 19590
mp 201 23348 2795
mp 23280 23312 23349
mp 23248 23274 23350
= 857 857
spec 23242 17 2795
mp 23352 23353 23007
intro 23354
mp 23244 23351 23355
mp 23127 23239 23356
mp 23083 23121 23357
= 857 854
= 22901 1
imp 23360 23096
spec 125 857 2795
spec 23361 854 23362
= 1 22887
refl 854
law 23365
subst 23364 854 345 2795 23366
subst 23360 345 854 23367 2795
mp 23359 23363 23368
mp 23079 23358 23369
mp 23073 23074 23370
intro 23371
mp 201 23372 8138
intro 23373
dne 23374
intro 23375
intro 23376
intro 23377
gen 23378
gen 23379
gen 23380
gen 23381
gen 23382
gen 23383
mp 867 23067 23384
intro 23385
mp 219 8207 15592
imp 1552 136
spec 125 5 2795
spec 23388 1 23389
subst 2378 1 5 2795 3758
mp 119 23390 23391
mp 123 2795 23392
intro 23393
mp 2386 23387 23394
intro 23395
gen 23396
gen 23397
mp 847 23386 23398
intro 23399
+ 5 282
= 23401 142
spec 13714 282 2795
* 5 717
+ 17 23404
= 23405 1
spec 14212 282 14213
subst 23406 283 142 22853 23407
mp 23402 23403 23408
intro 23409
mp 13716 2795 23410
intro 23411
gen 23412
mp 286 22848 23413
intro 23414
dne 23415
intro 23416
gen 23417
gen 23418
gen 23419
gen 23420
mp 844 23400 23421
intro 23422
s 16280
* 23424 1
* 22155 17
s 23426
= 23425 23427
imp 23428 89
all 23429
imp 23430 89
imp 1570 23431
all 23432
imp 23433 89
all 23434
imp 219 665
imp 253 23436
all 23437
* 6 271
s 23439
* 23440 1
* 20818 17
s 23442
= 23441 23443
imp 23444 89
all 23445
imp 23446 89
imp 512 23447
all 23448
imp 23449 89
all 23450
imp 23451 89
imp 23438 23452
imp 657 23453
spec 731 17 2795
spec 23454 5 23455
mp 782 23456 2795
mp 789 23457 2795
+ 22160 127
= 5 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 22711 23464
imp 23465 89
imp 964 21834
imp 275 23467
all 23468
all 23469
imp 23470 89
imp 23466 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
s 22850
* 716 345
+ 23478 17
* 23477 23479
+ 345 23480
= 23481 751
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
imp 749 23486
imp 23487 89
* 22182 127
s 23489
* 22181 291
+ 23491 142
* 23490 23492
+ 291 23493
= 23494 808
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
imp 806 23499
imp 23500 89
imp 815 23501
imp 800 23502
all 23503
all 23504
imp 23505 89
imp 23488 23506
imp 23507 89
s 617
* 276 142
+ 23510 5
* 23509 23511
+ 142 23512
spec 23474 23513 2795
= 25 716
imp 23515 89
all 23516
imp 23517 89
spec 6775 276 6776
= 143 716
imp 23520 89
all 23521
imp 23522 89
imp 8400 136
imp 16202 23524
= 143 17
imp 23526 89
all 23527
imp 23528 89
imp 123 920
imp 23529 23530
all 23531
spec 140 5 2795
spec 23532 127 23533
spec 23525 276 23534
mp 13632 23535 2795
+ 20723 1
= 23537 716
imp 23538 89
all 23539
imp 23540 89
= 143 20723
imp 23542 89
all 23543
imp 23544 89
* 51 345
= 4146 23546
imp 23547 89
all 23548
imp 23549 89
+ 23546 1
= 23551 5
imp 23552 89
all 23553
imp 23554 89
imp 23555 8400
imp 23550 23556
= 7058 17
imp 23558 89
all 23559
imp 23560 89
imp 123 16206
imp 23561 23562
all 23563
spec 140 127 2795
spec 23564 7389 23565
spec 23557 276 23566
= 127 7389
spec 15466 7389 15467
= 1 20723
spec 56 127 2795
refl 7389
law 23572
subst 23570 7389 127 23571 23573
mp 23568 23569 23574
mp 23545 23567 23575
= 23551 318
imp 23577 89
all 23578
imp 23579 89
imp 8400 23580
imp 16164 23581
= 249 849
imp 23583 89
all 23584
imp 23585 89
= 12173 1217
imp 23587 89
all 23588
imp 23589 89
imp 123 23590
imp 23586 23591
all 23592
= 12173 163
imp 23594 89
all 23595
imp 23596 89
imp 123 23597
imp 782 23598
all 23599
all 23600
spec 172 51 2795
spec 23601 183 23602
spec 23593 127 23603
spec 23582 127 23604
spec 489 17 2795
mp 16160 23605 23606
spec 107 127 2795
mp 7040 23607 23608
mp 23541 23576 23609
mp 23523 23536 23610
mp 23518 23519 23611
mp 749 2795 23612
* 1 23511
+ 23614 142
* 23615 277
+ 23616 5
= 23513 23617
spec 23483 23615 2795
s 759
* 23620 23479
+ 345 23621
* 1 23479
+ 23623 345
* 23624 717
+ 23625 17
= 23622 23626
s 22712
* 22154 271
+ 23629 5
* 23628 23630
+ 271 23631
* 1 23630
+ 23633 271
* 23634 22155
+ 23635 5
= 23632 23636
all 23637
s 22735
* 22181 17
+ 23640 5
* 23639 23641
+ 17 23642
* 1 23641
+ 23644 17
* 23645 22182
+ 23646 5
= 23643 23647
all 23648
all 23649
spec 744 276 2795
spec 23650 142 23651
spec 23638 5 23652
spec 23627 1 23653
mp 23618 23619 23654
intro 23655
mp 23485 23613 23656
intro 23657
mp 23488 2795 23658
= 22790 23493
imp 23660 89
all 23661
imp 23662 89
* 21374 1
= 23664 5
imp 23665 89
all 23666
imp 23667 89
+ 363 5
= 23669 21411
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
imp 21410 23674
imp 23675 89
imp 23668 23676
imp 21418 23677
+ 23629 127
* 23427 23679
= 184 21420
imp 23681 89
all 23682
imp 23683 89
+ 21425 17
= 415 23685
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
imp 23684 23690
imp 23691 89
* 21420 1
= 23693 5
imp 23694 89
all 23695
imp 23696 89
+ 415 5
= 23698 23685
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
imp 23684 23703
imp 23704 89
imp 23697 23705
imp 23692 23706
all 23707
= 184 21939
imp 23709 89
all 23710
imp 23711 89
+ 21944 17
= 2168 23713
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 23712 23718
imp 23719 89
* 21939 1
= 23721 5
imp 23722 89
all 23723
imp 23724 89
+ 2168 5
= 23726 23713
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
imp 23712 23731
imp 23732 89
imp 23725 23733
imp 23720 23734
all 23735
all 23736
= 2859 751
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 749 23742
imp 23743 89
+ 2859 5
= 23745 751
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
imp 749 23750
imp 23751 89
imp 763 23752
imp 23744 23753
all 23754
all 23755
all 23756
spec 777 271 2795
spec 23757 345 23758
spec 23737 5 23759
spec 23708 1 23760
spec 23678 23680 23761
mp 815 23762 2795
= 22790 23490
imp 23764 89
all 23765
imp 23766 89
* 1022 291
s 23768
* 23769 142
s 23770
= 23664 23771
imp 23772 89
all 23773
imp 23774 89
* 23771 5
= 23664 23776
imp 23777 89
all 23778
imp 23779 89
imp 23775 23780
= 23693 17
imp 23782 89
all 23783
imp 23784 89
= 23693 69
imp 23786 89
all 23787
imp 23788 89
imp 23785 23789
all 23790
spec 586 23424 2795
spec 23791 23427 23792
spec 23781 23679 23793
* 6 291
s 23795
* 23796 1
= 23797 23771
imp 23798 89
all 23799
imp 23800 89
imp 12328 23801
spec 23802 5 2795
mp 800 23803 2795
mp 23767 23794 23804
mp 23663 23763 23805
intro 23806
intro 23807
gen 23808
gen 23809
mp 23505 23659 23810
intro 23811
mp 23508 23514 23812
intro 23813
mp 23476 2795 23814
intro 23815
gen 23816
mp 23435 23458 23817
intro 23818
dne 23819
intro 23820
intro 23821
intro 23822
gen 23823
gen 23824
gen 23825
gen 23826
mp 839 23423 23827
intro 23828
mp 749 2795 2795
intro 23830
intro 23831
mp 757 2795 23832
intro 23833
dne 23834
mp 749 2795 23835
mp 755 2795 2795
intro 23837
intro 23838
mp 757 2795 23839
intro 23840
dne 23841
+ 271 17
= 23843 23459
imp 23844 89
all 23845
imp 23846 89
= 22712 17
imp 23848 89
all 23849
+ 291 127
+ 22187 142
= 23851 23852
imp 23853 89
all 23854
imp 23855 89
* 8 22155
+ 23857 127
= 23843 23858
spec 23854 8 2795
* 18 22182
+ 23861 142
= 9315 23862
* 5 22155
+ 23864 127
= 1 291
refl 271
law 23867
subst 23866 271 23865 2795 23868
* 17 22182
+ 23870 142
+ 23871 1
= 23872 23862
* 22182 5
= 1 23874
refl 22712
law 23876
subst 23875 22712 17 2795 23877
subst 1638 17 22712 23878 4008
+ 23871 23874
= 23880 1
* 1 9631
+ 531 127
+ 12975 23883
+ 5 23884
+ 5887 23885
+ 23882 23886
+ 1 23887
= 1 23862
= 23862 1
+ 12975 531
+ 5 23891
+ 5887 23892
+ 23882 23893
+ 1 23894
+ 23895 127
* 17 11638
+ 23897 12436
+ 17 23898
+ 1139 23899
+ 11639 23900
+ 5 23901
+ 23902 142
= 23903 1
+ 23894 127
+ 1 23905
+ 23901 142
+ 5 23907
= 23908 8
= 23907 1
+ 23893 127
+ 23882 23911
+ 23900 142
+ 11639 23913
+ 11639 1
= 23914 23915
= 23913 1
+ 23892 127
+ 5887 23918
+ 23899 142
+ 1139 23920
= 23921 17839
= 23920 1
+ 23891 127
+ 5 23924
+ 23898 142
+ 17 23926
= 23927 25
+ 23898 1
+ 23897 17898
= 23929 23930
* 127 9623
+ 23932 5
+ 23933 1
+ 23932 8
= 23934 23935
all 23936
spec 23 12975 2795
spec 23937 531 23938
spec 23931 127 23939
refl 23925
law 23941
subst 23928 23924 23884 23940 23942
+ 23899 1
+ 17 23929
= 23944 23945
+ 127 8
= 174 23947
all 23948
spec 23 5 2795
spec 23949 23891 23950
spec 23946 127 23951
subst 23923 23925 23885 23943 23952
refl 23919
law 23954
subst 23922 23918 23885 23953 23955
+ 23900 1
+ 1139 23944
= 23957 23958
+ 19838 1
+ 3328 8
= 23960 23961
all 23962
spec 23 5887 2795
spec 23963 23892 23964
spec 23959 127 23965
subst 23917 23919 23886 23956 23966
refl 23912
law 23968
subst 23916 23911 23886 23967 23969
+ 23901 1
+ 11639 23957
= 23971 23972
* 17 9623
+ 23974 5
+ 23975 1
+ 23974 8
= 23976 23977
all 23978
spec 23 23882 2795
spec 23979 23893 23980
spec 23973 127 23981
subst 23910 23912 23887 23970 23982
refl 23906
law 23984
subst 23909 23905 23887 23983 23985
+ 23902 1
+ 5 23971
= 23987 23988
spec 23 1 2795
spec 22 23894 23990
spec 23989 127 23991
subst 23904 23906 23888 23986 23992
= 23862 7679
= 23861 1
+ 9631 345
+ 51 23996
* 13 23997
+ 11638 271
+ 51 23999
* 15305 24000
= 24001 1
+ 23882 5887
+ 1 24003
+ 24004 23892
+ 11639 1139
+ 5 24006
+ 24007 23899
= 24008 1
+ 24003 23892
+ 1 24010
+ 24006 23899
+ 5 24012
= 24013 8
+ 24006 1
+ 11639 17839
= 24015 24016
spec 23979 5887 23980
spec 24017 23892 24018
refl 24011
law 24020
subst 24014 24010 23894 24019 24021
+ 24007 1
+ 5 24015
= 24023 24024
spec 22 24003 23990
spec 24025 23892 24026
subst 24009 24011 23895 24022 24027
* 1 23997
* 5 23997
+ 24029 24030
* 5 24000
* 17 24000
+ 24032 24033
= 24034 1
+ 24004 24030
+ 24007 24033
= 24037 24023
= 24033 1
* 5 23996
+ 7999 24040
* 17 23999
+ 11016 24042
= 24043 1
+ 5 24040
+ 17 24042
= 24046 25
+ 11638 1
* 17 24048
+ 23897 70
= 24049 24050
spec 17076 9631 17077
spec 24051 345 24052
refl 24045
law 24054
subst 24047 24040 23891 24053 24055
+ 1 24042
= 24043 24057
refl 24041
law 24059
subst 24058 7999 5 6850 24060
subst 24044 24045 23892 24056 24061
spec 17072 23996 17078
subst 24039 24041 23892 24062 24063
refl 24036
law 24065
subst 24038 24030 23892 24064 24066
+ 1 24033
= 24034 24068
= 24032 1
* 1 23996
+ 52 24071
* 5 23999
+ 7999 24073
= 24074 1
+ 1 24071
+ 5 24073
= 24077 8
* 5 24048
+ 11639 59
= 24079 24080
spec 73 9631 8010
spec 24081 345 24082
refl 24076
law 24084
subst 24078 24071 24003 24083 24085
+ 1 24073
= 24074 24087
refl 24072
law 24089
subst 24088 52 1 8003 24090
subst 24075 24076 24004 24086 24091
spec 8009 23996 8011
subst 24070 24072 24004 24092 24093
refl 24031
law 24095
subst 24069 24029 24004 24094 24096
subst 24035 24036 24005 24067 24097
* 15305 1
+ 59 70
= 24099 24100
spec 80 1 2795
spec 79 5 24102
spec 24101 23997 24103
subst 24002 24031 24005 24098 24104
subst 24002 24005 23895 24028 24105
* 13 22155
* 15305 22182
= 24108 24099
= 22182 1
+ 23996 51
+ 23999 51
= 24112 1
+ 51 345
+ 9631 24114
+ 11638 249
+ 51 24048
= 24116 24117
+ 9623 8
+ 9623 1
+ 5 24120
= 24119 24121
all 24122
spec 34 9631 2795
spec 24123 51 24124
spec 24118 345 24125
+ 9631 18780
+ 271 51
+ 11638 24128
= 24129 24048
spec 20147 51 20148
refl 24127
law 24132
subst 24130 18780 24114 24131 24133
+ 23999 1
+ 11638 7058
= 24135 24136
+ 9623 5
+ 24138 1
= 24139 24119
all 24140
spec 23 9631 2795
spec 24141 345 24142
spec 24137 51 24143
subst 24113 24127 24115 24134 24144
subst 24113 24115 23997 24126 24145
s 23996
= 1 24112
+ 23996 0
s 24149
+ 23999 0
s 24151
= 24152 208
add0 23996
law 24154
refl 24150
law 24156
subst 24153 24149 23996 24155 24157
addS 23996 0
law 24159
subst 24113 24150 24147 24158 24160
refl 24111
law 24162
subst 24148 24111 24147 24161 24163
= 22182 208
= 22181 1
* 7651 345
* 24114 271
= 24168 1
+ 345 9631
spec 20147 9631 20148
+ 23546 9631
* 51 271
+ 24173 11638
+ 1 11638
= 24174 24175
spec 56 345 2795
refl 24172
law 24178
subst 24176 23546 345 24177 24179
* 24114 1
+ 55 348
= 24181 24182
spec 6438 142 6439
spec 24183 345 24184
subst 24169 24172 24170 24180 24185
subst 24169 24170 23996 24171 24186
= 22181 3503
= 849 1
= 1 18780
= 18780 1
= 18459 208
add0 142
law 24193
refl 7689
law 24195
subst 24192 7688 142 24194 24196
addS 142 0
law 24198
subst 24191 7689 317 24197 24199
refl 7683
law 24201
subst 24190 7683 317 24200 24202
subst 24189 7683 7651 18783 24203
refl 22154
law 24205
subst 24188 317 7651 24204 24206
subst 24166 24167 23996 24187 24207
refl 22155
law 24209
subst 24165 22154 23996 24208 24210
subst 24110 24147 24111 24164 24211
subst 24110 24111 23997 24146 24212
refl 24107
law 24214
subst 24109 22155 23997 24213 24215
= 23861 22187
refl 23857
law 24218
subst 24217 8 13 15327 24219
subst 23995 24107 23998 24216 24220
subst 23995 23998 23895 24106 24221
refl 23858
law 24223
subst 23994 23857 23895 24222 24224
subst 23890 23896 23888 23993 24225
subst 23889 23858 23888 24226 24224
+ 23885 24004
+ 12436 142
+ 23897 24229
+ 17 24230
+ 24231 24007
= 24232 1
+ 5887 23884
+ 23882 24234
+ 1 24235
+ 5 24236
+ 1139 24230
+ 11639 24238
+ 5 24239
+ 17 24240
= 24241 1
+ 5 24235
+ 1 24243
+ 17 24239
+ 5 24245
= 24246 8
= 24245 1
+ 5 24234
+ 23882 24249
+ 17 24238
+ 11639 24251
= 24252 23915
+ 17 17839
+ 1139 25
= 24254 24255
+ 5 128
= 23947 24257
all 24258
spec 34 5 2795
spec 24259 5887 24260
spec 24256 23884 24261
refl 24250
law 24263
subst 24253 24249 23886 24262 24264
+ 17 23915
+ 11639 25
= 24266 24267
spec 24259 23882 24260
spec 24268 24234 24269
subst 24248 24250 23887 24265 24270
refl 24244
law 24272
subst 24247 24243 23887 24271 24273
spec 24259 1 24260
spec 32 24235 24275
subst 24242 24244 23888 24274 24276
+ 23884 24004
+ 5 24278
+ 24230 24007
+ 17 24280
= 24281 25
= 24280 1
+ 5887 23883
+ 23882 24284
+ 1 24285
+ 12975 24286
+ 1139 24229
+ 11639 24288
+ 5 24289
+ 23897 24290
= 24291 1
+ 12975 24285
+ 1 24293
+ 23897 24289
+ 5 24295
= 24296 8
= 24295 1
+ 12975 24284
+ 23882 24299
+ 23897 24288
+ 11639 24301
= 24302 23915
+ 23897 17839
+ 23897 1
+ 1139 24305
= 24304 24306
+ 23932 1
+ 5 24308
= 23935 24309
all 24310
spec 34 12975 2795
spec 24311 5887 24312
spec 24307 23883 24313
refl 24300
law 24315
subst 24303 24299 24234 24314 24316
+ 23897 23915
+ 11639 24305
= 24318 24319
spec 24311 23882 24312
spec 24320 24284 24321
subst 24298 24300 24235 24317 24322
refl 24294
law 24324
subst 24297 24293 24235 24323 24325
+ 23897 8
+ 5 24305
= 24327 24328
spec 24311 1 24312
spec 24329 24285 24330
subst 24292 24294 24236 24326 24331
+ 23883 24004
+ 12975 24333
+ 24229 24007
+ 23897 24335
= 24336 24305
= 24335 1
+ 23882 17812
+ 1 24339
+ 531 24340
+ 11639 17814
+ 5 24342
+ 12436 24343
= 24344 1
+ 531 24339
+ 1 24346
+ 12436 24342
+ 5 24348
= 24349 8
= 24348 1
+ 531 17812
+ 23882 24352
+ 12436 17814
+ 11639 24354
= 24355 23915
+ 12436 17839
+ 1139 17898
= 24357 24358
+ 15062 8
+ 15062 1
+ 5 24361
= 24360 24362
all 24363
spec 34 531 2795
spec 24364 5887 24365
spec 24359 127 24366
refl 24353
law 24368
subst 24356 24352 24284 24367 24369
+ 12436 23915
+ 11639 17898
= 24371 24372
spec 24364 23882 24365
spec 24373 17812 24374
subst 24351 24353 24285 24370 24375
refl 24347
law 24377
subst 24350 24346 24285 24376 24378
+ 12436 8
+ 5 17898
= 24380 24381
spec 24364 1 24365
spec 24382 24339 24383
subst 24345 24347 24286 24379 24384
+ 127 24004
+ 531 24386
+ 142 24007
+ 12436 24388
= 24389 17898
= 24388 1
+ 127 24003
+ 1 24392
+ 142 24006
+ 5 24394
= 24395 8
= 24394 1
+ 23882 17852
+ 142 1139
+ 11639 24399
= 24400 23915
refl 24398
law 24402
subst 24401 17852 17812 17853 24403
+ 142 23915
+ 11639 143
= 24405 24406
+ 345 8
+ 5 4146
= 24408 24409
all 24410
spec 34 127 2795
spec 24411 23882 24412
spec 24407 5887 24413
subst 24397 24398 24339 24404 24414
refl 24393
law 24416
subst 24396 24392 24339 24415 24417
spec 24411 1 24412
spec 18774 24003 24419
subst 24391 24393 24340 24418 24420
refl 24387
law 24422
subst 24390 24386 24340 24421 24423
+ 24229 1
+ 12436 143
= 24425 24426
+ 19884 1
= 24428 24360
all 24429
spec 23 531 2795
spec 24430 127 24431
spec 24427 24004 24432
subst 24338 24387 24341 24424 24433
subst 24338 24341 24286 24385 24434
refl 24334
law 24436
subst 24337 24333 24286 24435 24437
+ 24230 1
+ 23897 24425
= 24439 24440
spec 23937 23883 23938
spec 24441 24004 24442
subst 24283 24334 24287 24438 24443
subst 24283 24287 24236 24332 24444
refl 24279
law 24446
subst 24282 24278 24236 24445 24447
+ 24231 1
+ 17 24439
= 24449 24450
spec 23949 23884 23950
spec 24451 24004 24452
subst 24233 24279 24237 24448 24453
subst 24233 24237 23888 24277 24454
+ 23885 22712
+ 24231 23874
= 24457 24449
= 23874 1
* 23997 1
* 24000 5
= 24461 1
* 23996 1
+ 55 24463
* 23999 5
+ 256 24465
= 24466 1
+ 1 24463
+ 5 24465
= 24469 8
= 24465 1
+ 13443 348
* 11638 5
+ 24473 394
= 24474 1
+ 23882 348
+ 11639 394
= 24477 23915
refl 24476
law 24479
subst 24478 348 5887 12690 24480
= 24474 15611
= 24473 1
* 142 5887
* 345 1139
= 24485 1
* 5240 345
* 531 1
* 5 348
= 24488 24489
spec 85 142 3512
spec 24490 345 24491
* 1103 345
* 346 271
= 24494 3503
refl 24493
law 24496
subst 24495 1103 5240 12699 24497
= 1 24494
spec 12995 1 12996
spec 5252 345 24500
subst 24499 24493 24484 24501 24497
subst 24486 24493 24487 24498 24502
subst 24486 24487 23882 24492 24503
* 345 394
= 24505 348
refl 13444
law 24507
subst 24506 348 5887 12690 24508
spec 13010 1 13011
subst 24483 13444 24484 24509 24510
subst 24483 24484 23882 24504 24511
refl 24472
law 24513
subst 24482 13443 23882 24512 24514
subst 24475 24476 24003 24481 24515
* 23999 1
+ 13008 396
= 24517 24518
* 24138 1
* 9623 1
+ 24521 59
= 24520 24522
all 24523
spec 80 9631 2795
spec 24524 345 24525
spec 24519 1 24526
subst 24471 24472 24003 24516 24527
refl 24468
law 24529
subst 24470 24463 24003 24528 24530
+ 1 24465
= 24466 24532
refl 24464
law 24534
subst 24533 55 1 3043 24535
subst 24467 24468 24004 24531 24536
* 24000 1
+ 55 24517
= 24538 24539
spec 6438 23996 6439
spec 24540 1 24541
subst 24462 24464 24004 24537 24542
= 23874 64
subst 24544 22155 23997 24213 23877
subst 24459 24460 24004 24543 24545
refl 24456
law 24547
subst 24458 22712 24004 24546 24548
+ 1 23874
= 23880 24550
= 23871 1
= 23871 7679
= 23870 1
= 23870 70
refl 23864
law 24556
subst 24555 22155 23997 24213 24557
subst 24554 24030 23892 24064 24558
refl 23865
law 24560
subst 24553 23864 23892 24559 24561
subst 24552 23918 23885 23953 24562
+ 23865 22712
refl 24564
law 24565
subst 24551 23865 23885 24563 24566
subst 23881 24456 24228 24549 24567
subst 23881 24228 23888 24455 24568
subst 23881 23888 23858 24227 24569
subst 23873 22712 17 23879 24570
subst 23863 23865 271 23869 24571
mp 23859 23860 24572
intro 24573
mp 23856 2795 24574
intro 24575
gen 24576
mp 23850 2795 24577
intro 24578
dne 24579
mp 23847 2795 24580
intro 24581
gen 24582
mp 754 23842 24583
intro 24584
dne 24585
mp 768 23836 24586
intro 24587
intro 24588
intro 24589
gen 24590
gen 24591
gen 24592
gen 24593
gen 24594
mp 778 23829 24595
intro 24596
* 319 1537
+ 127 24598
= 24599 1
* 1 5230
* 17 6864
* 1 24602
+ 17 1399
+ 5 24604
+ 24603 24605
+ 13493 24606
+ 24601 24607
+ 64 24608
* 5 1537
+ 24610 127
* 24611 317
+ 24612 17
= 1 24613
= 24613 1
+ 24603 24604
+ 13493 24616
+ 24601 24617
+ 64 24618
+ 24619 5
* 5 1397
* 127 6913
* 5 24622
+ 127 6019
+ 24623 24624
+ 12518 24625
+ 24621 24626
+ 3508 24627
+ 24628 17
= 24629 1
+ 24618 5
+ 64 24631
+ 24627 17
+ 3508 24633
= 24634 13088
= 24633 1
+ 24617 5
+ 24601 24637
+ 24626 17
+ 24621 24639
+ 24621 1
= 24640 24641
= 24639 1
+ 24616 5
+ 13493 24644
+ 24625 17
+ 12518 24646
+ 12518 1
= 24647 24648
= 24646 1
+ 24604 5
+ 24603 24651
+ 24624 17
+ 24623 24653
+ 24623 1
= 24654 24655
= 24653 1
+ 5 1399
+ 17 24658
+ 127 25
+ 17 128
= 24660 24661
spec 18775 5 18776
spec 24662 1399 24663
+ 1399 5
+ 17 24665
+ 6019 17
+ 127 24667
= 24668 128
spec 17770 5 17771
refl 24666
law 24671
subst 24669 24665 24658 24670 24672
+ 24624 1
+ 127 17768
= 24674 24675
spec 18791 1399 18792
spec 24676 5 24677
subst 24657 24666 24659 24673 24678
subst 24657 24659 24605 24664 24679
refl 24652
law 24681
subst 24656 24651 24605 24680 24682
+ 24625 1
+ 24623 24674
= 24684 24685
* 142 7017
* 17 24687
+ 24688 5
+ 24689 1
+ 24688 8
= 24690 24691
all 24692
spec 23 24603 2795
spec 24693 24604 24694
spec 24686 5 24695
subst 24650 24652 24606 24683 24696
refl 24645
law 24698
subst 24649 24644 24606 24697 24699
+ 24626 1
+ 12518 24684
= 24701 24702
* 17 9631
+ 24704 5
+ 24705 1
+ 24704 8
= 24706 24707
all 24708
spec 23 13493 2795
spec 24709 24616 24710
spec 24703 5 24711
subst 24643 24645 24607 24700 24712
refl 24638
law 24714
subst 24642 24637 24607 24713 24715
+ 24627 1
+ 24621 24701
= 24717 24718
* 17 1030
+ 24720 5
+ 24721 1
+ 24720 8
= 24722 24723
all 24724
spec 23 24601 2795
spec 24725 24617 24726
spec 24719 5 24727
subst 24636 24638 24608 24716 24728
refl 24632
law 24730
subst 24635 24631 24608 24729 24731
+ 24628 1
+ 3508 24717
= 24733 24734
+ 24665 1
+ 1399 8
= 24736 24737
all 24738
spec 23 64 2795
spec 24739 24618 24740
spec 24735 5 24741
subst 24630 24632 24609 24732 24742
= 24613 42
= 24612 1
+ 13493 17
+ 64 24746
* 24747 7649
+ 12518 127
+ 3508 24749
* 24750 7651
= 24751 1
+ 64 24601
+ 24753 24617
+ 3508 24621
+ 24755 1
+ 3508 24641
= 24756 24757
spec 24739 24601 24740
spec 24758 24617 24759
* 64 7649
* 24746 7649
+ 24761 24762
* 3508 7651
* 24749 7651
+ 24764 24765
= 24766 1
+ 24753 24762
+ 24755 24765
= 24769 24756
= 24765 1
+ 13493 24603
+ 24772 24604
+ 12518 24623
+ 24774 1
+ 12518 24655
= 24775 24776
spec 24709 24603 24710
spec 24777 24604 24778
* 13493 7649
* 17 7649
+ 24780 24781
* 12518 7651
* 127 7651
+ 24783 24784
= 24785 1
+ 24772 24781
+ 24774 24784
= 24788 24775
= 24784 1
+ 11016 1399
+ 10989 6019
= 24792 17769
refl 24791
law 24794
subst 24793 11016 17 11933 24795
* 127 249
+ 10989 575
= 24797 24798
spec 17846 51 17847
spec 24799 127 24800
subst 24790 24791 24604 24796 24801
refl 24787
law 24803
subst 24789 24781 24604 24802 24804
+ 1 24784
= 24785 24806
= 24783 1
* 13493 51
* 13493 127
+ 24809 24810
* 12518 51
* 12518 142
+ 24812 24813
= 24814 1
+ 13493 24810
+ 12518 24813
= 24817 24648
= 24813 1
* 1399 127
* 1 24820
* 6019 142
* 5 24822
= 24823 59
spec 13554 127 13555
refl 24821
law 24826
subst 24824 24820 24602 24825 24827
* 12518 1
* 5 13552
= 24829 24830
spec 85 1399 3512
spec 24831 127 24832
subst 24819 24821 24603 24828 24833
refl 24816
law 24835
subst 24818 24810 24603 24834 24836
+ 1 24813
= 24814 24838
spec 53 13493 2795
refl 24811
law 24841
subst 24839 24809 13493 24840 24842
subst 24815 24816 24772 24837 24843
* 12518 249
+ 24812 24829
= 24845 24846
* 24704 8
* 24704 5
* 24704 1
+ 24849 24850
= 24848 24851
all 24852
spec 74 13493 2795
spec 24853 51 24854
spec 24847 127 24855
subst 24808 24811 24772 24844 24856
refl 24782
law 24858
subst 24807 24780 24772 24857 24859
subst 24786 24787 24773 24805 24860
* 24749 1
+ 24829 575
= 24862 24863
* 24705 1
+ 24850 59
= 24865 24866
all 24867
spec 80 13493 2795
spec 24868 17 24869
spec 24864 7649 24870
subst 24771 24782 24773 24861 24871
subst 24771 24773 24617 24779 24872
refl 24768
law 24874
subst 24770 24762 24617 24873 24875
+ 1 24765
= 24766 24877
= 24764 1
* 64 51
* 64 127
+ 24880 24881
* 3508 51
* 3508 142
+ 24883 24884
= 24885 1
+ 64 24881
+ 3508 24884
= 24888 13088
spec 3511 127 3513
refl 24887
law 24891
subst 24889 24881 24601 24890 24892
+ 1 24884
= 24885 24894
spec 53 64 2795
refl 24882
law 24897
subst 24895 24880 64 24896 24898
subst 24886 24887 24753 24893 24899
* 3508 249
+ 24883 3509
= 24901 24902
* 1399 8
* 1399 5
+ 24905 13526
= 24904 24906
all 24907
spec 74 64 2795
spec 24908 51 24909
spec 24903 127 24910
subst 24879 24882 24753 24900 24911
refl 24763
law 24913
subst 24878 24761 24753 24912 24914
subst 24767 24768 24754 24876 24915
* 24750 1
+ 3509 24862
= 24917 24918
* 24665 1
+ 13526 59
= 24920 24921
all 24922
spec 80 64 2795
spec 24923 24746 24924
spec 24919 7649 24925
subst 24752 24763 24754 24916 24926
subst 24752 24754 24619 24760 24927
* 24747 315
* 24750 317
= 24930 24917
refl 24929
law 24932
subst 24931 315 7649 7702 24933
* 1 317
= 24612 24935
= 24611 1
+ 64 13493
+ 24938 17
+ 3508 12518
+ 24940 1
+ 3508 24648
= 24941 24942
spec 24739 13493 24740
spec 24943 17 24944
= 24611 9315
= 24610 1
* 1 24658
* 5 25
+ 3508 59
= 24949 24950
spec 73 5 8010
spec 24951 1399 24952
= 24610 59
= 1537 1
= 1537 42
refl 734
law 24957
subst 24956 646 1399 12298 24958
subst 24955 24665 24658 24670 24959
refl 737
law 24961
subst 24954 734 24658 24960 24962
subst 24947 24948 24938 24953 24963
refl 738
law 24965
subst 24946 737 24938 24964 24966
subst 24937 24939 24747 24945 24967
refl 739
law 24969
subst 24936 738 24747 24968 24970
subst 24745 24929 24748 24934 24971
subst 24745 24748 24619 24928 24972
refl 740
law 24974
subst 24744 739 24619 24973 24975
subst 24615 24620 24609 24743 24976
subst 24614 740 24609 24977 24975
+ 24603 24658
+ 13493 24979
+ 24601 24980
+ 64 24981
+ 17 24982
+ 17 6019
+ 24623 24984
+ 12518 24985
+ 24621 24986
+ 3508 24987
+ 127 24988
= 24989 1
+ 17 24981
+ 64 24991
+ 127 24987
+ 3508 24993
= 24994 13088
= 24993 1
+ 17 24980
+ 24601 24997
+ 127 24986
+ 24621 24999
= 25000 24641
= 24999 1
+ 17 24979
+ 13493 25003
+ 127 24985
+ 12518 25005
= 25006 24648
= 25005 1
+ 24603 24659
+ 127 24984
+ 24623 25010
= 25011 24655
refl 25009
law 25013
subst 25012 24659 24605 24664 25014
+ 127 24655
+ 24623 128
= 25016 25017
spec 18775 24603 18776
spec 25018 24658 25019
subst 25008 25009 24606 25015 25020
refl 25004
law 25022
subst 25007 25003 24606 25021 25023
+ 127 24648
+ 12518 128
= 25025 25026
spec 18775 13493 18776
spec 25027 24979 25028
subst 25002 25004 24607 25024 25029
refl 24998
law 25031
subst 25001 24997 24607 25030 25032
+ 127 24641
+ 24621 128
= 25034 25035
spec 18775 24601 18776
spec 25036 24980 25037
subst 24996 24998 24608 25033 25038
refl 24992
law 25040
subst 24995 24991 24608 25039 25041
+ 127 13088
+ 3508 128
= 25043 25044
spec 18775 64 18776
spec 25045 24981 25046
subst 24990 24992 24609 25042 25047
= 24599 128
= 24598 1
+ 1 1244
+ 51 25051
* 25052 24658
+ 5 5902
+ 51 25054
* 25055 24984
= 25056 1
+ 24601 24772
+ 64 25058
+ 24658 25059
+ 24621 24774
+ 3508 25061
+ 24984 25062
= 25063 1
+ 24603 1399
+ 13493 25065
+ 24601 25066
+ 64 25067
+ 5 25068
+ 24623 6019
+ 12518 25070
+ 24621 25071
+ 3508 25072
+ 17 25073
= 25074 1
+ 5 25067
+ 64 25076
+ 17 25072
+ 3508 25078
= 25079 13088
= 25078 1
+ 5 25066
+ 24601 25082
+ 17 25071
+ 24621 25084
= 25085 24641
= 25084 1
+ 5 25065
+ 13493 25088
+ 17 25070
+ 12518 25090
= 25091 24648
+ 17 24655
+ 24623 25
= 25093 25094
spec 24259 24603 24260
spec 25095 1399 25096
refl 25089
law 25098
subst 25092 25088 24979 25097 25099
+ 17 24648
+ 12518 25
= 25101 25102
spec 24259 13493 24260
spec 25103 25065 25104
subst 25087 25089 24980 25100 25105
refl 25083
law 25107
subst 25086 25082 24980 25106 25108
+ 17 24641
+ 24621 25
= 25110 25111
spec 24259 24601 24260
spec 25112 25066 25113
subst 25081 25083 24981 25109 25114
refl 25077
law 25116
subst 25080 25076 24981 25115 25117
+ 17 13088
+ 3508 25
= 25119 25120
spec 24259 64 24260
spec 25121 25067 25122
subst 25075 25077 24982 25118 25123
+ 1399 25059
+ 5 25125
+ 6019 25062
+ 17 25127
= 25128 25
= 25127 1
+ 1399 25058
+ 64 25131
+ 6019 25061
+ 3508 25133
= 25134 13088
= 25133 1
+ 1399 24772
+ 24601 25137
+ 6019 24774
+ 24621 25139
= 25140 24641
= 25139 1
+ 1399 24603
+ 13493 25143
+ 6019 24623
+ 12518 25145
= 25146 24648
spec 17770 24603 17771
refl 25144
law 25149
subst 25147 25143 25065 25148 25150
+ 6019 24648
+ 12518 17768
= 25152 25153
+ 9631 8
+ 9631 1
+ 5 25156
= 25155 25157
all 25158
spec 34 1399 2795
spec 25159 13493 25160
spec 25154 24603 25161
subst 25142 25144 25066 25151 25162
refl 25138
law 25164
subst 25141 25137 25066 25163 25165
+ 6019 24641
+ 24621 17768
= 25167 25168
spec 25159 24601 25160
spec 25169 24772 25170
subst 25136 25138 25067 25166 25171
refl 25132
law 25173
subst 25135 25131 25067 25172 25174
+ 6019 13088
+ 3508 17768
= 25176 25177
spec 25159 64 25160
spec 25178 25058 25179
subst 25130 25132 25068 25175 25180
refl 25126
law 25182
subst 25129 25125 25068 25181 25183
+ 24984 1
+ 17 17768
= 25185 25186
spec 23949 1399 23950
spec 25187 25059 25188
subst 25064 25126 25069 25184 25189
subst 25064 25069 24982 25124 25190
* 51 24658
* 25051 24658
+ 25192 25193
* 51 24984
* 25054 24984
+ 25195 25196
= 25197 1
+ 24658 25193
+ 24984 25196
= 25200 25185
= 25196 1
+ 24601 24603
+ 24938 25203
+ 24621 24623
+ 24940 25205
= 25206 1
+ 13493 25203
+ 64 25208
+ 12518 25205
+ 3508 25210
= 25211 13088
+ 12518 24641
+ 24621 24648
= 25213 25214
+ 24704 1
+ 5 25216
= 24707 25217
all 25218
spec 34 13493 2795
spec 25219 24601 25220
spec 25215 24603 25221
refl 25209
law 25223
subst 25212 25208 25058 25222 25224
spec 24943 25203 24944
subst 25207 25209 25059 25225 25226
* 1244 24658
+ 24948 25228
* 5 24984
* 5902 24984
+ 25230 25231
= 25232 1
+ 24938 25228
+ 24940 25231
= 25235 24941
= 25231 1
* 1244 5
* 1244 1399
+ 25238 25239
* 5902 17
* 5902 6019
+ 25241 25242
= 25243 1
+ 24601 25239
+ 24621 25242
= 25246 24641
= 25242 1
* 127 1399
* 1 25249
* 142 6019
* 5 25251
= 25252 59
= 25251 1
* 646 127
* 1536 142
= 25256 5240
refl 25255
law 25258
subst 25257 646 1399 12298 25259
= 1 25256
* 142 575
= 9541 25262
spec 5253 17 5254
spec 25263 127 25264
subst 25261 25255 25249 25265 25259
subst 25254 25255 24820 25260 25266
subst 25254 24820 24602 24825 25267
refl 25250
law 25269
subst 25253 25249 24602 25268 25270
spec 13507 1399 13508
subst 25248 25250 24603 25271 25272
refl 25245
law 25274
subst 25247 25239 24603 25273 25275
+ 1 25242
= 25243 25277
= 25241 1
* 1 163
* 5 161
= 25281 59
refl 25280
law 25283
subst 25282 163 5230 5243 25284
spec 13507 5 13508
subst 25279 25280 24601 25285 25286
refl 25240
law 25288
subst 25278 25238 24601 25287 25289
subst 25244 25245 25203 25276 25290
* 5902 25
+ 25241 13505
= 25292 25293
* 1881 8
* 1881 5
+ 25296 12534
= 25295 25297
all 25298
spec 74 1244 2795
spec 25299 5 25300
spec 25294 1399 25301
subst 25237 25240 25203 25291 25302
refl 25234
law 25304
subst 25236 25228 25203 25303 25305
+ 1 25231
= 25232 25307
refl 25229
law 25309
subst 25308 24948 24938 24953 25310
subst 25233 25234 25204 25306 25311
* 25054 1
+ 59 13505
= 25313 25314
spec 79 1244 24102
spec 25315 24658 25316
subst 25202 25229 25204 25312 25317
subst 25202 25204 25059 25227 25318
refl 25199
law 25320
subst 25201 25193 25059 25319 25321
+ 1 25196
= 25197 25323
= 25195 1
* 51 1399
+ 256 25326
* 51 6019
+ 3680 25328
= 25329 1
+ 5 25326
+ 17 25328
= 25332 25
spec 56 1399 2795
refl 25331
law 25335
subst 25333 25326 1399 25334 25336
+ 1 25328
= 25329 25338
refl 25327
law 25340
subst 25339 256 5 7665 25341
subst 25330 25331 24658 25337 25342
* 51 25
+ 3680 55
= 25344 25345
spec 6418 5 6419
spec 25346 1399 25347
subst 25325 25327 24658 25343 25348
refl 25194
law 25350
subst 25324 25192 24658 25349 25351
subst 25198 25199 25060 25322 25352
* 25055 1
+ 55 25313
= 25354 25355
spec 6438 25051 6439
spec 25356 24658 25357
subst 25057 25194 25060 25353 25358
subst 25057 25060 24982 25191 25359
* 25052 734
* 25055 1537
= 25362 25354
refl 25361
law 25364
subst 25363 734 24658 24960 25365
* 1 1537
= 24598 25367
= 319 1
+ 25051 51
+ 25054 51
= 25371 1
+ 51 1244
+ 1 25373
+ 5 249
= 25375 6386
spec 34 1 2795
spec 33 51 25377
spec 25376 1244 25378
+ 1244 51
+ 1 25380
+ 5902 51
+ 5 25382
= 25383 8
+ 5902 1
+ 1 5902
= 25385 25386
spec 15 1244 2795
spec 25387 51 25388
refl 25381
law 25390
subst 25384 25380 25373 25389 25391
+ 25054 1
+ 5 25385
= 25393 25394
spec 22 1244 23990
spec 25395 51 25396
subst 25372 25381 25374 25392 25397
subst 25372 25374 25052 25379 25398
s 25051
= 1 25371
+ 25051 0
s 25402
+ 25054 0
s 25404
= 25405 208
add0 25051
law 25407
refl 25403
law 25409
subst 25406 25402 25051 25408 25410
addS 25051 0
law 25412
subst 25372 25403 25400 25411 25413
refl 25370
law 25415
subst 25401 25370 25400 25414 25416
= 319 208
= 318 1
* 7649 1
* 7651 5
= 25421 1
+ 55 575
+ 256 1101
= 25424 1
+ 1 575
+ 5 1101
= 25427 8
refl 25426
law 25429
subst 25428 575 1244 13512 25430
+ 1 1101
= 25424 25432
refl 25423
law 25434
subst 25433 55 1 3043 25435
subst 25425 25426 25051 25431 25436
spec 7672 1 7673
subst 25422 25423 25051 25437 25438
= 318 64
refl 495
law 25441
subst 25440 315 7649 7702 25442
subst 25419 25420 25051 25439 25443
refl 733
law 25445
subst 25418 495 25051 25444 25446
subst 25369 25400 25370 25417 25447
subst 25369 25370 25052 25399 25448
refl 735
law 25450
subst 25368 733 25052 25449 25451
subst 25050 25361 25053 25366 25452
subst 25050 25053 24982 25360 25453
refl 736
law 25455
subst 25049 735 24982 25454 25456
subst 24600 24983 24609 25048 25457
subst 24600 24609 740 24978 25458
gen 25459
gen 25460
gen 25461
gen 25462
mp 745 24597 25463
intro 25464
imp 512 23431
all 25466
imp 25467 89
all 25468
imp 25469 89
imp 219 25470
all 25471
spec 25471 1 2795
mp 107 25473 3733
intro 25474
imp 494 23431
all 25476
imp 25477 89
all 25478
imp 25479 89
imp 414 25480
imp 25471 25481
all 25482
imp 1911 723
all 25484
imp 25485 89
all 25486
imp 25487 89
imp 112 25488
ind 25471
s 16215
* 25491 1
* 277 0
s 25493
= 25492 25494
imp 25495 89
all 25496
imp 25497 89
imp 1911 25498
all 25499
spec 25486 0 2795
mp 25500 25501 2949
intro 25502
intro 25503
mp 25489 25490 25504
spec 22671 5 22672
mp 117 25506 22674
mp 414 25507 2795
mp 219 2795 25508
* 22182 17
s 25510
= 23441 25511
imp 25512 89
all 25513
imp 25514 89
imp 13725 25515
all 25516
imp 25517 89
all 25518
imp 25519 89
* 677 5
= 25521 23628
imp 25522 89
all 25523
imp 25524 89
imp 25525 89
all 25526
* 802 5
= 25528 23639
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 1570 25535
imp 7040 25536
imp 22180 25537
imp 12324 25538
imp 16210 5929
imp 253 25540
all 25541
* 951 5
s 23664
= 25543 25544
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
imp 414 25551
imp 13716 25552
imp 25542 25553
imp 12348 25554
all 25555
imp 661 12582
imp 253 25557
all 25558
* 983 5
* 21494 1
s 25561
= 25560 25562
imp 25563 89
all 25564
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 414 25569
imp 672 25570
imp 25559 25571
imp 12898 25572
all 25573
all 25574
spec 693 127 2795
spec 25575 17 25576
spec 25556 17 25577
spec 25539 5 25578
mp 657 25579 2795
mp 668 25580 2795
mp 7036 25581 7077
mp 1004 25582 2795
= 7 849
imp 25584 89
all 25585
imp 25586 89
* 23769 17
s 25588
= 23797 25589
imp 25590 89
all 25591
imp 25592 89
imp 25587 25593
all 25594
imp 25595 89
all 25596
imp 25597 89
= 7 1022
imp 25599 89
all 25600
imp 25601 89
* 22426 1
* 22457 17
s 25604
= 25603 25605
imp 25606 89
all 25607
imp 25608 89
imp 25602 25609
all 25610
imp 25611 89
all 25612
imp 25613 89
* 142 25589
+ 25615 17
* 23769 25616
s 25617
= 23797 25618
imp 25619 89
all 25620
imp 25621 89
imp 25587 25622
all 25623
* 17 23628
+ 25625 1
spec 25612 25626 2795
* 983 1
= 25628 5
imp 25629 89
all 25630
imp 25631 89
s 23874
* 23490 25633
* 127 25633
+ 25635 5
* 22182 25636
s 25637
= 1 25618
* 23769 1
s 25640
* 142 25641
+ 25642 1
* 23769 25643
s 25644
* 23771 25641
= 25645 25646
* 22457 1
s 25648
* 5 25649
+ 25650 1
* 22457 25651
s 25652
* 22457 5
s 25654
* 25655 25649
= 25653 25656
all 25657
spec 704 22182 2795
spec 25658 127 25659
spec 25647 5 25660
refl 25638
law 25662
subst 25639 25638 25634 25661 25663
imp 3719 89
* 23771 25589
= 23797 25666
imp 25667 89
all 25668
imp 25669 89
* 22457 345
s 25671
= 25628 25672
imp 25673 89
all 25674
imp 25675 89
* 25672 5
= 25628 25677
imp 25678 89
all 25679
imp 25680 89
imp 25676 25681
= 23721 17
imp 25683 89
all 25684
imp 25685 89
= 23721 69
imp 25687 89
all 25688
imp 25689 89
imp 25686 25690
all 25691
* 208 271
s 25693
spec 586 25694 2795
spec 25692 23490 25695
spec 25682 25633 25696
= 25603 25672
imp 25698 89
all 25699
imp 25700 89
imp 12328 25701
spec 25702 1 2795
spec 224 142 8206
spec 246 142 13726
mp 25587 25705 2795
mp 21637 25704 25706
mp 25665 25707 2795
mp 1545 25703 25708
mp 23801 25697 25709
mp 25670 2795 25710
intro 25711
* 22457 127
s 25713
* 25672 25714
= 25603 25715
imp 25716 89
all 25717
imp 25718 89
subst 2378 1 142 2795 3758
* 1022 363
s 25721
* 25722 1
= 25723 5
imp 25724 89
all 25725
imp 25726 89
* 25633 23490
= 1 25666
* 23771 1
* 1 23771
= 25730 25731
spec 66 23490 2795
spec 25732 25633 25733
refl 25634
law 25735
subst 25729 25634 25728 25734 25736
* 21464 1
= 25738 25589
imp 25739 89
all 25740
imp 25741 89
= 25723 25714
imp 25743 89
all 25744
imp 25745 89
* 25714 5
= 25723 25747
imp 25748 89
all 25749
imp 25750 89
imp 25746 25751
* 3260 415
s 25753
* 25754 1
= 25755 17
imp 25756 89
all 25757
imp 25758 89
= 25755 69
imp 25760 89
all 25761
imp 25762 89
imp 25759 25763
all 25764
spec 586 21435 2795
spec 25765 25633 25766
spec 25752 23490 25767
* 21435 17
= 25769 25633
spec 25740 17 2795
mp 25770 25771 2795
intro 25772
mp 25742 25768 25773
subst 25727 25728 25634 25737 25774
subst 25719 142 1 25720 25775
mp 25670 2795 25776
intro 25777
mp 25665 25712 25778
intro 25779
dne 25780
subst 25632 25634 25638 25664 25781
intro 25782
gen 25783
mp 25624 25627 25784
intro 25785
mp 25614 2795 25786
intro 25787
gen 25788
mp 25524 2795 25789
intro 25790
dne 25791
mp 25598 2795 25792
intro 25793
gen 25794
mp 25527 25583 25795
intro 25796
dne 25797
mp 25520 2795 25798
intro 25799
gen 25800
mp 25469 25509 25801
intro 25802
dne 25803
intro 25804
intro 25805
gen 25806
mp 25483 25505 25807
mp 25472 25475 25808
intro 25809
intro 25810
gen 25811
gen 25812
mp 732 25465 25813
intro 25814
* 17 7469
+ 25816 5
* 127 25817
s 25818
= 25819 1
* 5 2531
* 1 25821
+ 3519 3508
+ 25822 25823
+ 51 25824
s 646
* 25826 7469
= 1 25827
= 25827 1
+ 51 3508
+ 51 3519
* 25830 25831
+ 51 1399
* 25833 7503
= 25834 1
+ 25822 3508
+ 25831 25836
* 5 24602
+ 25838 1399
+ 7503 25839
= 25840 1
+ 3519 25836
+ 51 25842
+ 5230 25839
+ 51 25844
= 25845 249
+ 25838 1
+ 5230 25847
+ 5230 1
+ 25838 25849
= 25848 25850
+ 1397 8
+ 5 7507
= 25852 25853
all 25854
spec 34 3519 2795
spec 25855 25822 25856
spec 25851 3508 25857
refl 25843
law 25859
subst 25846 25842 25824 25858 25860
+ 7503 1
+ 51 25849
= 25862 25863
spec 6388 3519 6389
spec 25864 25836 25865
subst 25841 25843 25825 25861 25866
* 51 25831
* 3508 25831
+ 25868 25869
* 51 7503
* 1399 7503
+ 25871 25872
= 25873 1
+ 25831 25869
+ 7503 25872
= 25876 25862
= 25872 1
+ 3508 25822
+ 1399 1
+ 1 1399
= 25880 25881
spec 15 3508 2795
spec 25882 25822 25883
* 3508 3519
+ 24883 25885
* 1399 51
* 1399 5230
+ 25887 25888
= 25889 1
+ 3508 25885
+ 1399 25888
= 25892 25880
= 25888 1
* 1 2531
* 5 25895
* 5 6864
* 17 25897
= 25898 1
* 64 2531
spec 3511 2531 3513
* 59 2531
* 69 6864
* 1 6864
= 25903 25904
refl 25902
law 25906
subst 25905 59 64 3522 25907
= 1 25903
spec 84 2531 3532
subst 25909 25902 25896 25910 25907
subst 25899 25902 25900 25908 25911
subst 25899 25900 25822 25901 25912
* 17 3519
* 5 25914
* 127 5230
* 17 25916
= 25917 70
= 25916 1
* 3519 17
spec 13533 17 13534
* 70 17
* 163 127
= 25923 1244
refl 25922
law 25925
subst 25924 70 3519 10318 25926
= 1 25923
spec 3529 17 13542
subst 25928 25922 25914 25929 25926
subst 25919 25922 25920 25927 25930
subst 25919 25920 25895 25921 25931
refl 25915
law 25933
subst 25918 25914 25895 25932 25934
spec 15134 3519 15135
subst 25894 25915 25896 25935 25936
subst 25894 25896 25822 25913 25937
refl 25891
law 25939
subst 25893 25885 25822 25938 25940
+ 1 25888
= 25889 25942
spec 53 3508 2795
refl 25886
law 25945
subst 25943 24883 3508 25944 25946
subst 25890 25891 25879 25941 25947
* 1399 249
+ 25887 13526
= 25949 25950
* 6019 8
+ 13427 13552
= 25952 25953
all 25954
spec 74 3508 2795
spec 25955 51 25956
spec 25951 3519 25957
subst 25878 25886 25879 25948 25958
subst 25878 25879 25836 25884 25959
refl 25875
law 25961
subst 25877 25869 25836 25960 25962
+ 1 25872
= 25873 25964
= 25871 1
* 51 3519
+ 2422 25967
* 51 5230
+ 2422 25969
= 25970 1
+ 51 25967
+ 51 25969
= 25973 249
spec 56 3519 2795
refl 25972
law 25976
subst 25974 25967 3519 25975 25977
+ 1 25969
= 25970 25979
refl 25968
law 25981
subst 25980 2422 51 6402 25982
subst 25971 25972 25831 25978 25983
spec 6414 3519 6420
subst 25966 25968 25831 25984 25985
refl 25870
law 25987
subst 25965 25868 25831 25986 25988
subst 25874 25875 25837 25963 25989
* 25833 1
+ 55 13526
= 25991 25992
spec 6438 3508 6439
spec 25993 25831 25994
subst 25835 25870 25837 25990 25995
subst 25835 25837 25825 25867 25996
* 25830 695
* 25833 7469
= 25999 25991
= 7469 1
+ 3519 51
+ 1 5230
= 25849 26003
spec 15 3519 2795
spec 26004 51 26005
s 3519
= 1 7506
= 7506 1
+ 3519 0
s 26010
= 7523 208
add0 3519
law 26013
refl 26011
law 26015
subst 26012 26010 3519 26014 26016
addS 3519 0
law 26018
subst 26009 26011 26007 26017 26019
refl 26002
law 26021
subst 26008 26002 26007 26020 26022
= 7469 208
refl 695
law 26025
subst 26024 70 3519 10318 26026
subst 26001 26007 26002 26023 26027
subst 26001 26002 25831 26006 26028
refl 25998
law 26030
subst 26000 695 25831 26029 26031
* 1 7469
= 25827 26033
= 25826 1
+ 3508 51
spec 25882 51 25883
s 3508
+ 1399 51
= 1 26039
= 26039 1
+ 3508 0
s 26042
+ 1399 0
s 26044
= 26045 208
add0 3508
law 26047
refl 26043
law 26049
subst 26046 26042 3508 26048 26050
addS 3508 0
law 26052
subst 26041 26043 26038 26051 26053
refl 26036
law 26055
subst 26040 26036 26038 26054 26056
= 25826 208
refl 700
law 26059
subst 26058 69 3508 6053 26060
subst 26035 26038 26036 26057 26061
subst 26035 26036 25830 26037 26062
refl 701
law 26064
subst 26034 700 25830 26063 26065
subst 25829 25998 25832 26032 26066
subst 25829 25832 25825 25997 26067
subst 25828 701 25825 26068 26065
+ 25824 51
+ 5230 1399
+ 25838 26071
+ 26072 51
= 26073 1
+ 51 25823
+ 25822 26075
+ 25838 249
+ 51 25847
= 26077 26078
* 17 24622
+ 26080 8
+ 26080 1
+ 5 26082
= 26081 26083
all 26084
spec 34 25822 2795
spec 26085 51 26086
spec 26079 25823 26087
+ 25823 51
+ 25822 26089
+ 26071 51
+ 25838 26091
= 26092 25847
= 26091 1
+ 3519 25830
+ 5230 249
= 26096 25863
spec 25855 51 25856
spec 26097 3508 26098
+ 3519 26036
+ 5230 26039
= 26101 25849
refl 26100
law 26103
subst 26102 26036 25830 26037 26104
+ 26071 1
+ 5230 25880
= 26106 26107
+ 1397 5
+ 26109 1
= 26110 25852
all 26111
spec 23 3519 2795
spec 26112 3508 26113
spec 26108 51 26114
subst 26094 26100 26095 26105 26115
subst 26094 26095 26075 26099 26116
refl 26090
law 26118
subst 26093 26089 26075 26117 26119
+ 26072 1
+ 25838 26106
= 26121 26122
+ 26080 5
+ 26124 1
= 26125 26081
all 26126
spec 23 25822 2795
spec 26127 25823 26128
spec 26123 51 26129
subst 26074 26090 26076 26120 26130
subst 26074 26076 25825 26088 26131
s 25824
= 1 26073
+ 25824 0
s 26135
+ 26072 0
s 26137
= 26138 208
add0 25824
law 26140
refl 26136
law 26142
subst 26139 26135 25824 26141 26143
addS 25824 0
law 26145
subst 26074 26136 26133 26144 26146
refl 26070
law 26148
subst 26134 26070 26133 26147 26149
= 25819 208
= 25818 1
* 1 3508
+ 26153 5
+ 1 26154
* 17 26155
* 5 1399
+ 26157 17
+ 5 26158
* 127 26159
= 26160 1
* 17 26154
+ 70 26162
* 127 26158
+ 163 26164
= 26165 1
+ 3519 26162
+ 5230 26164
= 26168 25849
= 26164 1
* 17 26153
+ 26171 69
* 127 26157
+ 26173 646
= 26174 1
+ 25822 69
+ 25838 646
= 26177 25847
refl 26176
law 26179
subst 26178 69 3508 6053 26180
+ 1 646
= 26174 26182
= 26173 1
* 17 3508
* 1 26185
* 5 25249
= 26187 59
= 25249 1
* 3508 17
spec 15134 17 15135
* 69 17
= 25255 1244
refl 26192
law 26194
subst 26193 69 3508 6053 26195
= 1 25255
spec 15144 17 15145
subst 26197 26192 26185 26198 26195
subst 26189 26192 26190 26196 26199
subst 26189 26190 25821 26191 26200
refl 26186
law 26202
subst 26188 26185 25821 26201 26203
* 3519 3508
spec 13533 3508 13534
* 70 3508
* 163 1399
= 26208 13493
refl 26207
law 26210
subst 26209 70 3519 10318 26211
= 1 26208
spec 3529 3508 13542
subst 26213 26207 26171 26214 26211
subst 26184 26207 26205 26212 26215
subst 26184 26205 26186 26206 26216
subst 26184 26186 25822 26204 26217
refl 26172
law 26219
subst 26183 26171 25822 26218 26220
subst 26175 26176 25836 26181 26221
+ 26157 1
* 127 26223
+ 26173 575
= 26224 26225
spec 17846 26153 17847
spec 26226 5 26227
subst 26170 26172 25836 26222 26228
refl 26167
law 26230
subst 26169 26162 25836 26229 26231
+ 1 26164
= 26165 26233
refl 26163
law 26235
subst 26234 70 3519 10318 26236
subst 26166 26167 25842 26232 26237
spec 17846 1 17847
spec 17075 26154 26239
subst 26161 26163 25842 26238 26240
subst 26161 25842 25824 25858 26241
= 25818 575
= 25817 1
+ 26154 1
+ 26158 5
= 26246 1
+ 26153 13
+ 26157 8
+ 5 26223
= 26249 26250
* 17 6019
+ 26252 8
+ 26252 1
+ 5 26254
= 26253 26255
all 26256
spec 34 26153 2795
spec 26257 1 26258
spec 26251 5 26259
+ 26153 8
+ 26157 18
= 26262 26223
refl 26261
law 26264
subst 26263 8 13 15327 26265
+ 26158 1
+ 26157 25
= 26267 26268
+ 26252 5
+ 26270 1
= 26271 26253
all 26272
spec 23 26153 2795
spec 26273 5 26274
spec 26269 1 26275
subst 26247 26261 26248 26266 26276
subst 26247 26248 26155 26260 26277
= 25817 13
= 25816 1
* 5 25831
* 17 7503
= 26282 1
+ 5 26153
spec 14212 26153 14213
* 5 3519
+ 7999 26286
* 17 5230
+ 11016 26288
= 26289 1
+ 5 26286
+ 17 26288
= 26292 25
= 26288 1
* 64 17
spec 3511 17 3513
* 59 17
* 69 127
= 26298 1244
refl 26297
law 26300
subst 26299 59 64 3522 26301
= 1 26298
spec 84 17 3532
subst 26303 26297 26286 26304 26301
subst 26294 26297 26295 26302 26305
subst 26294 26295 26153 26296 26306
refl 26291
law 26308
subst 26293 26286 26153 26307 26309
+ 1 26288
= 26289 26311
refl 26287
law 26313
subst 26312 7999 5 6850 26314
subst 26290 26291 26284 26310 26315
spec 17072 3519 17078
subst 26283 26287 26284 26316 26317
subst 26283 26284 26154 26285 26318
= 25816 70
refl 696
law 26321
subst 26320 695 25831 26029 26322
subst 26280 26281 26154 26319 26323
refl 697
law 26325
subst 26279 696 26154 26324 26326
subst 26244 26245 26155 26278 26327
refl 698
law 26329
subst 26243 697 26155 26328 26330
subst 26152 26156 25824 26242 26331
refl 699
law 26333
subst 26151 698 25824 26332 26334
subst 25820 26133 26070 26150 26335
subst 25820 26070 25825 26132 26336
subst 25820 25825 701 26069 26337
gen 26338
gen 26339
gen 26340
mp 705 25815 26341
intro 26342
* 20818 5
* 21435 1
s 26345
= 26344 26346
imp 26347 89
all 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
= 58 345
imp 26354 89
all 26355
spec 22179 208 2795
spec 489 1 2795
mp 489 26357 26358
spec 13733 127 13734
+ 208 5
= 26361 17
spec 510 5 2795
+ 6 17
= 26364 1
+ 51 13
+ 183 5
= 1 26367
= 26367 1
+ 9270 5
= 26370 1
+ 51 18
= 26372 249
refl 6386
law 26374
subst 26373 8 13 15327 26375
+ 9270 1
+ 51 25
= 26377 26378
spec 6388 5 6389
spec 26379 1 26380
subst 26371 6386 26366 26376 26381
= 26367 13
= 183 1
spec 14212 51 14213
= 1 9314
= 9314 1
= 9322 208
refl 7359
law 26389
subst 26388 7358 5 14944 26390
addS 5 0
law 26392
subst 26387 7359 6 26391 26393
refl 7354
law 26395
subst 26386 7354 6 26394 26396
subst 26384 7354 6384 26385 26397
refl 7
law 26399
subst 26383 6 6384 26398 26400
subst 26369 6385 26366 26382 26401
subst 26368 7 26366 26402 26400
+ 249 5
spec 6387 5 7986
= 26364 42
refl 26361
law 26407
subst 26406 208 249 7379 26408
subst 26365 26404 26366 26405 26409
subst 26365 26366 7 26403 26410
subst 26365 7 17 2795 26411
mp 26362 26363 26412
intro 26413
mp 512 26360 26414
mp 6936 26415 2795
mp 1570 26359 26416
* 22317 5
s 25738
= 26418 26419
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
* 20818 1
* 20817 20817
* 20817 26428
s 26429
= 26427 26430
imp 26431 89
all 26432
= 249 20817
imp 26434 89
all 26435
imp 26436 89
spec 644 673 2795
= 249 318
imp 26439 89
all 26440
imp 26441 89
imp 253 26442
imp 16164 26443
spec 573 183 2795
spec 26444 345 26445
mp 16160 26446 23606
mp 12348 26447 2795
mp 26437 26438 26448
* 849 363
s 26450
* 26451 5
s 25723
= 26452 26453
imp 26454 89
all 26455
imp 26456 89
imp 26457 89
all 26458
imp 26459 89
* 317 22316
* 7214 26461
+ 26462 5
* 22317 26463
= 26464 26419
imp 26465 89
all 26466
imp 26467 89
* 315 20817
* 4287 26469
+ 26470 1
spec 26458 26471 2795
* 20818 26471
* 21435 26470
s 26474
= 26473 26475
spec 26466 26470 2795
= 26464 1
* 20818 26470
+ 26479 26427
* 22317 26462
+ 26481 26418
= 26482 1
+ 26479 26430
* 22316 22316
* 22316 26485
s 26486
+ 26481 26487
= 26488 1
* 801 26470
s 26490
+ 26479 26491
* 21373 26462
s 26493
+ 26481 26494
= 26495 1
+ 20818 801
* 26497 26470
s 26498
+ 22317 21373
* 26500 26462
s 26501
* 1 26462
s 26503
= 26502 26504
= 1 21464
= 21464 1
+ 315 183
* 26508 271
s 26509
+ 317 315
* 26511 291
s 26512
= 26513 1
+ 20817 801
s 26515
= 1 26500
+ 22317 1
+ 22316 1
s 26519
= 26518 26520
spec 11 20817 2795
spec 26521 801 26522
refl 26497
law 26524
subst 26517 26497 26516 26523 26525
= 26513 208
* 26511 1
+ 856 495
= 26528 26529
+ 849 5
* 26531 1
+ 22889 59
= 26532 26533
all 26534
spec 80 315 2795
spec 26535 183 26536
spec 26530 271 26537
refl 26510
law 26539
subst 26527 26509 26515 26538 26540
subst 26514 26516 26497 26526 26541
s 3517
= 21464 26543
+ 315 17
s 26545
= 1 26511
addS 315 17
law 26548
refl 26508
law 26550
subst 26547 26508 26546 26549 26551
= 849 208
+ 317 127
= 1 26554
refl 26545
law 26556
subst 26555 26545 142 2795 26557
refl 317
law 26559
subst 26553 142 26545 26558 26560
subst 24189 26546 26508 26552 26561
refl 21435
law 26563
subst 26544 317 26508 26562 26564
subst 26507 26510 26497 26542 26565
subst 26506 21435 26497 26566 26564
refl 26499
law 26568
subst 26505 26497 21435 26567 26569
+ 26479 26490
s 26571
+ 26481 26493
s 26573
= 26574 208
= 1 26501
* 26500 1
* 22317 1
* 21373 1
+ 26578 26579
= 26577 26580
+ 26451 5
* 26582 1
* 26451 1
+ 26584 59
= 26583 26585
all 26586
spec 80 20818 2795
spec 26587 801 26588
spec 26581 26470 26589
refl 26498
law 26591
subst 26576 26498 26571 26590 26592
refl 26572
law 26594
subst 26575 26571 26498 26593 26595
addS 26479 26490
law 26597
subst 26496 26572 26499 26596 26598
subst 26496 26499 26475 26570 26599
+ 26481 208
= 26488 26601
= 1 26493
= 26493 1
* 183 4287
* 271 26469
* 26605 26606
* 291 26461
* 1 26608
= 26609 26486
* 315 7214
= 1 26611
= 26611 1
* 315 16227
* 317 7205
= 26615 856
refl 26614
law 26617
subst 26616 16227 271 2795 26618
+ 26157 5230
+ 3508 26620
+ 5 26621
= 1 26615
= 26615 1
+ 5 3508
* 7649 26625
* 7651 24604
= 26627 1
+ 26625 26620
+ 24604 1
+ 17 25880
= 26630 26631
spec 23949 3508 23950
spec 26632 26620 26633
* 51 26625
* 127 26625
+ 26635 26636
* 51 24604
* 142 24604
+ 26638 26639
= 26640 1
+ 26625 26636
+ 24604 26639
= 26643 26630
= 26639 1
+ 5230 26157
spec 7509 26157 7510
* 127 3508
+ 163 26648
* 142 1399
+ 161 26650
= 26651 1
+ 5230 26648
+ 1397 26650
= 26654 7507
= 26650 1
* 5 646
* 17 1536
= 26658 70
refl 26657
law 26660
subst 26659 646 1399 12298 26661
* 5230 17
spec 5234 17 5235
* 163 17
* 161 127
= 26666 1244
refl 26665
law 26668
subst 26667 163 5230 5243 26669
= 1 26666
spec 5249 17 5255
subst 26671 26665 26648 26672 26669
subst 26656 26665 26663 26670 26673
subst 26656 26663 26657 26664 26674
subst 26656 26657 26157 26662 26675
refl 26653
law 26677
subst 26655 26648 26157 26676 26678
+ 1 26650
= 26651 26680
refl 26649
law 26682
subst 26681 163 5230 5243 26683
subst 26652 26653 26646 26679 26684
* 142 25
+ 161 1103
= 26686 26687
* 345 8
+ 346 348
= 26689 26690
all 26691
spec 74 127 2795
spec 26692 5 26693
spec 26688 3508 26694
subst 26645 26649 26646 26685 26695
subst 26645 26646 26620 26647 26696
refl 26642
law 26698
subst 26644 26636 26620 26697 26699
+ 1 26639
= 26640 26701
= 26638 1
* 51 3508
+ 256 26704
+ 3680 25326
= 26706 1
+ 5 26704
+ 17 25326
= 26709 25
spec 56 3508 2795
refl 26708
law 26712
subst 26710 26704 3508 26711 26713
+ 1 25326
= 26706 26715
refl 26705
law 26717
subst 26716 256 5 7665 26718
subst 26707 26708 26625 26714 26719
spec 25346 3508 25347
subst 26703 26705 26625 26720 26721
refl 26637
law 26723
subst 26702 26635 26625 26722 26724
subst 26641 26642 26629 26700 26725
spec 7672 26625 7673
subst 26628 26637 26629 26726 26727
subst 26628 26629 26622 26634 26728
* 7649 16227
* 7651 7205
= 26731 7670
= 7205 1
* 9270 5
* 7649 17
= 26735 1
+ 256 69
+ 3680 646
= 26738 1
+ 5 69
+ 17 646
= 26741 25
refl 26740
law 26743
subst 26742 69 3508 6053 26744
= 26738 26182
refl 26737
law 26747
subst 26746 256 5 7665 26748
subst 26739 26740 26625 26745 26749
= 25420 25423
spec 6438 17 6439
spec 26751 5 26752
subst 26736 26737 26625 26750 26753
= 7205 3519
refl 16227
law 26756
subst 26755 183 9270 9335 26757
subst 26733 26734 26625 26754 26758
refl 26730
law 26760
subst 26732 16227 26625 26759 26761
* 1 7205
= 26615 26763
subst 26764 315 7649 7702 26618
subst 26624 26730 26626 26762 26765
subst 26624 26626 26622 26729 26766
subst 26623 26614 26622 26767 26618
* 9270 7646
+ 17 1397
* 7649 26770
= 26771 1
+ 3508 26157
+ 7646 26773
+ 1399 26252
+ 26770 26775
= 26776 1
+ 5230 26773
+ 5 26778
+ 1397 26775
+ 17 26780
= 26781 25
= 26780 1
+ 3508 26646
+ 1397 26252
+ 1399 26785
= 26786 25880
refl 26784
law 26788
subst 26787 26646 26620 26647 26789
+ 1397 25880
+ 1399 7507
= 26791 26792
+ 1030 8
+ 5 17916
= 26794 26795
all 26796
spec 34 5230 2795
spec 26797 3508 26798
spec 26793 26157 26799
subst 26783 26784 26621 26790 26800
refl 26779
law 26802
subst 26782 26778 26621 26801 26803
+ 26770 1
+ 17 7507
= 26805 26806
spec 23949 5230 23950
spec 26807 26773 26808
subst 26777 26779 26622 26804 26809
* 51 7646
* 17 7646
+ 26811 26812
* 51 26770
* 127 26770
+ 26814 26815
= 26816 1
+ 7646 26812
+ 26770 26815
= 26819 26805
= 26815 1
+ 69 26288
* 127 1397
+ 646 26823
= 26824 1
+ 3508 26288
+ 1399 26823
= 26827 25880
= 26823 1
* 3508 127
spec 15134 127 15135
* 646 142
= 26832 5240
refl 26298
law 26834
subst 26833 69 3508 6053 26835
= 1 26832
spec 15144 127 15145
subst 26837 26298 26288 26838 26835
subst 26829 26298 26830 26836 26839
subst 26829 26830 26157 26831 26840
refl 26826
law 26842
subst 26828 26288 26157 26841 26843
+ 1 26823
= 26824 26845
refl 26822
law 26847
subst 26846 69 3508 6053 26848
subst 26825 26826 26773 26844 26849
* 127 25
+ 646 575
= 26851 26852
spec 17846 5 17847
spec 26853 5230 26854
subst 26821 26822 26773 26850 26855
refl 26818
law 26857
subst 26820 26812 26773 26856 26858
+ 1 26815
= 26816 26860
= 26814 1
+ 256 25969
* 51 1397
+ 3680 26864
= 26865 1
+ 5 25969
+ 17 26864
= 26868 25
spec 56 5230 2795
refl 26867
law 26871
subst 26869 25969 5230 26870 26872
+ 1 26864
= 26865 26874
refl 26863
law 26876
subst 26875 256 5 7665 26877
subst 26866 26867 7646 26873 26878
spec 25346 5230 25347
subst 26862 26863 7646 26879 26880
refl 26813
law 26882
subst 26861 26811 7646 26881 26883
subst 26817 26818 26774 26859 26884
spec 26751 7646 26752
subst 26772 26813 26774 26885 26886
subst 26772 26774 26622 26810 26887
* 9270 4287
* 7649 7214
= 26890 25420
refl 26889
law 26892
subst 26891 4287 7646 7706 26893
* 1 7214
= 26611 26895
refl 26605
law 26897
subst 26896 183 9270 9335 26898
subst 26613 26889 26769 26894 26899
subst 26613 26769 26622 26888 26900
subst 26613 26622 26614 26768 26901
subst 26613 26614 20817 26619 26902
subst 26612 26605 20817 26903 26898
* 22316 1
= 26905 26486
= 1 26608
= 26608 1
* 271 315
* 26909 20817
* 291 317
* 26911 22316
* 1 22316
= 26912 26913
spec 3540 315 3541
refl 26910
law 26916
subst 26914 26909 20817 26915 26917
= 1 26912
* 26911 1
* 291 856
= 26920 26921
spec 3585 315 3586
spec 26922 20817 26923
subst 26919 26910 26606 26924 26917
subst 26908 26910 26428 26918 26925
refl 26606
law 26927
subst 26907 26606 26428 26926 26928
refl 26429
law 26930
subst 26906 26428 26606 26929 26931
subst 26610 20817 26605 26904 26932
* 7214 1
* 21373 26934
* 26611 448
= 26935 26936
* 21419 59
* 318 2201
= 26938 26939
all 26940
* 6661 59
* 1217 70
= 26942 26943
all 26944
all 26945
spec 652 183 2795
spec 26946 271 26947
spec 26941 4287 26948
spec 26937 26469 26949
subst 26604 26607 26429 26933 26950
refl 26490
law 26952
subst 26603 26490 26429 26951 26953
refl 26484
law 26955
subst 26602 26429 26490 26954 26956
subst 26489 26492 26475 26600 26957
+ 26481 1
= 26482 26959
refl 26480
law 26961
subst 26960 26427 26430 2795 26962
subst 26483 26484 26475 26958 26963
+ 26462 1
* 22317 26965
+ 26481 26578
= 26966 26967
* 26451 8
+ 26452 26584
= 26969 26970
all 26971
spec 74 20818 2795
spec 26972 26470 26973
spec 26968 1 26974
subst 26478 26480 26475 26964 26975
mp 26476 26477 26976
intro 26977
mp 26468 26472 26978
intro 26979
mp 26460 2795 26980
intro 26981
gen 26982
mp 26433 26449 26983
intro 26984
dne 26985
mp 26426 2795 26986
intro 26987
gen 26988
mp 26356 26417 26989
intro 26990
dne 26991
mp 26353 2795 26992
intro 26993
gen 26994
mp 413 2795 26995
intro 26996
dne 26997
intro 26998
intro 26999
intro 27000
intro 27001
gen 27002
gen 27003
gen 27004
gen 27005
mp 694 26343 27006
intro 27007
* 1536 69
= 27009 1
* 127 83
* 127 69
* 142 27012
= 27013 1
* 127 3510
* 161 163
= 1 27016
spec 5249 70 5255
refl 648
law 27019
subst 27017 648 27015 27018 27020
= 27013 1103
= 27012 1
* 17 163
= 1 27024
= 27024 1
= 27024 70
refl 3510
law 27028
subst 27027 70 3519 10318 27029
subst 27026 26286 26153 26307 27030
subst 27025 3510 26153 27031 27029
* 17 64
= 26648 1
* 1 69
= 26657 59
refl 27035
law 27037
subst 27036 69 3508 6053 27038
* 3519 5
spec 13533 5 13534
* 70 5
= 26665 3519
refl 27042
law 27044
subst 27043 70 3519 10318 27045
= 1 26665
spec 3529 5 13542
subst 27047 27042 27033 27048 27045
subst 27034 27042 27040 27046 27049
subst 27034 27040 27035 27041 27050
subst 27034 27035 26153 27039 27051
= 27012 575
refl 83
law 27054
subst 27053 59 64 3522 27055
subst 27023 27033 26153 27052 27056
subst 27023 26153 3510 27032 27057
refl 27011
law 27059
subst 27022 83 3510 27058 27060
subst 27014 27015 648 27021 27061
spec 25263 59 25264
subst 27010 27011 648 27062 27063
gen 27064
gen 27065
gen 27066
gen 27067
mp 653 27008 27068
intro 27069
spec 484 1 2795
mp 253 27071 2795
* 17 2531
s 27073
= 16230 27074
imp 27075 89
all 27076
imp 27077 89
s 59
* 6 27079
= 27080 639
spec 27076 27079 2795
s 64
* 208 27083
* 1 6639
s 27085
= 27084 27086
subst 1657 5 208 2795 3752
* 6 5
s 27089
* 7873 27090
= 27091 1
+ 6639 27085
+ 6639 27093
+ 6639 27094
+ 1 27095
+ 1 27096
+ 1 27097
+ 51 27098
+ 51 27099
* 208 7161
s 27101
* 6 2436
s 27103
= 1 27104
= 27104 1
+ 27099 51
+ 637 638
+ 637 27108
+ 637 27109
+ 5 27110
+ 5 27111
+ 5 27112
+ 51 27113
+ 27114 51
= 27115 1
+ 27098 51
+ 51 27117
+ 27113 51
+ 51 27119
= 27120 249
= 27119 1
+ 51 27097
+ 1 27123
spec 25376 27097 25378
+ 27097 51
+ 1 27126
+ 27112 51
+ 5 27128
= 27129 8
= 27128 1
+ 51 27096
+ 1 27132
spec 25376 27096 25378
+ 27096 51
+ 1 27135
+ 27111 51
+ 5 27137
= 27138 8
= 27137 1
+ 51 27095
+ 1 27141
spec 25376 27095 25378
+ 27095 51
+ 1 27144
+ 27110 51
+ 5 27146
= 27147 8
= 27146 1
+ 51 27094
+ 6639 27150
+ 637 249
= 27152 8095
spec 8086 51 8087
spec 27153 27094 27154
+ 27094 51
+ 6639 27156
+ 27109 51
+ 637 27158
= 27159 2442
= 27158 1
+ 51 27093
+ 6639 27162
spec 27153 27093 27154
+ 27093 51
+ 6639 27165
+ 27108 51
+ 637 27167
= 27168 2442
= 27167 1
+ 51 27085
+ 6639 27171
spec 27153 27085 27154
+ 27085 51
+ 6639 27174
+ 638 51
+ 637 27176
= 27177 2442
+ 638 1
+ 1 638
= 27179 27180
spec 15 27085 2795
spec 27181 51 27182
refl 27175
law 27184
subst 27178 27174 27171 27183 27185
+ 27108 1
+ 637 27179
= 27187 27188
+ 2531 5
+ 27190 1
= 27191 8083
all 27192
spec 23 6639 2795
spec 27193 27085 27194
spec 27189 51 27195
subst 27170 27175 27172 27186 27196
subst 27170 27172 27162 27173 27197
refl 27166
law 27199
subst 27169 27165 27162 27198 27200
+ 27109 1
+ 637 27187
= 27202 27203
spec 27193 27093 27194
spec 27204 51 27205
subst 27161 27166 27163 27201 27206
subst 27161 27163 27150 27164 27207
refl 27157
law 27209
subst 27160 27156 27150 27208 27210
+ 27110 1
+ 637 27202
= 27212 27213
spec 27193 27094 27194
spec 27214 51 27215
subst 27149 27157 27151 27211 27216
subst 27149 27151 27141 27155 27217
refl 27145
law 27219
subst 27148 27144 27141 27218 27220
+ 27111 1
+ 5 27212
= 27222 27223
spec 22 27095 23990
spec 27224 51 27225
subst 27140 27145 27142 27221 27226
subst 27140 27142 27132 27143 27227
refl 27136
law 27229
subst 27139 27135 27132 27228 27230
+ 27112 1
+ 5 27222
= 27232 27233
spec 22 27096 23990
spec 27234 51 27235
subst 27131 27136 27133 27231 27236
subst 27131 27133 27123 27134 27237
refl 27127
law 27239
subst 27130 27126 27123 27238 27240
+ 27113 1
+ 5 27232
= 27242 27243
spec 22 27097 23990
spec 27244 51 27245
subst 27122 27127 27124 27241 27246
subst 27122 27124 27099 27125 27247
refl 27118
law 27249
subst 27121 27117 27099 27248 27250
+ 27114 1
+ 51 27242
= 27252 27253
spec 6388 27098 6389
spec 27254 51 27255
subst 27116 27118 27100 27251 27256
s 27099
= 1 27115
+ 27099 0
s 27260
+ 27114 0
s 27262
= 27263 208
add0 27099
law 27265
refl 27261
law 27267
subst 27264 27260 27099 27266 27268
addS 27099 0
law 27270
subst 27116 27261 27258 27269 27271
refl 27107
law 27273
subst 27259 27107 27258 27272 27274
= 27104 208
= 27103 1
* 249 7980
+ 5 637
+ 5 27279
+ 51 27280
* 6384 27281
= 27282 1
+ 1 27094
+ 7980 27284
+ 5 27109
+ 27281 27286
= 27287 1
+ 7979 27284
+ 51 27289
+ 27280 27286
+ 51 27291
= 27292 249
= 27291 1
+ 7978 27284
+ 1 27295
+ 27279 27286
+ 5 27297
= 27298 8
= 27297 1
+ 6639 27284
+ 1 27301
+ 637 27286
+ 5 27303
= 27304 8
spec 8082 27094 8088
refl 27302
law 27307
subst 27305 27301 27096 27306 27308
+ 27279 1
= 27310 8081
spec 22 6639 23990
spec 27311 27284 27312
subst 27300 27302 27097 27309 27313
refl 27296
law 27315
subst 27299 27295 27097 27314 27316
+ 27280 1
+ 5 27310
= 27318 27319
spec 22 7978 23990
spec 27320 27284 27321
subst 27294 27296 27098 27317 27322
refl 27290
law 27324
subst 27293 27289 27098 27323 27325
+ 27281 1
+ 51 27318
= 27327 27328
spec 6388 7979 6389
spec 27329 27284 27330
subst 27288 27290 27099 27326 27331
* 51 7980
* 1 7980
+ 27333 27334
* 51 27281
* 5 27281
+ 27336 27337
= 27338 1
+ 7980 27334
+ 27281 27337
= 27341 27327
= 27337 1
* 1 7979
+ 52 27344
* 5 27280
+ 7999 27346
= 27347 1
+ 1 27344
+ 5 27346
= 27350 8
= 27346 1
* 1 7978
+ 6639 27353
* 5 27279
+ 637 27355
= 27356 2442
* 5 8
+ 637 59
= 27358 27359
spec 73 1 8010
spec 27360 6639 27361
refl 27354
law 27363
subst 27357 27353 27093 27362 27364
spec 27360 7978 27361
subst 27352 27354 27094 27365 27366
refl 27349
law 27368
subst 27351 27344 27094 27367 27369
+ 1 27346
= 27347 27371
refl 27345
law 27373
subst 27372 52 1 8003 27374
subst 27348 27349 27284 27370 27375
spec 8009 7979 8011
subst 27343 27345 27284 27376 27377
refl 27340
law 27379
subst 27342 27334 27284 27378 27380
+ 1 27337
= 27338 27382
= 27336 1
* 51 7979
+ 2422 27385
* 51 27280
+ 2422 27387
= 27388 1
+ 51 27385
+ 51 27387
= 27391 249
= 27387 1
* 51 7978
+ 55 27394
* 51 27279
+ 256 27396
= 27397 1
+ 1 27394
+ 5 27396
= 27400 8
= 27396 1
* 51 6639
+ 55 27403
* 51 637
+ 256 27405
= 27406 1
+ 1 27403
+ 5 27405
= 27409 8
spec 56 6639 2795
refl 27408
law 27412
subst 27410 27403 6639 27411 27413
+ 1 27405
= 27406 27415
refl 27404
law 27417
subst 27416 55 1 3043 27418
subst 27407 27408 7978 27414 27419
spec 6418 1 6419
spec 6417 6639 27421
subst 27402 27404 7978 27420 27422
refl 27399
law 27424
subst 27401 27394 7978 27423 27425
+ 1 27396
= 27397 27427
refl 27395
law 27429
subst 27428 55 1 3043 27430
subst 27398 27399 7979 27426 27431
spec 6417 7978 27421
subst 27393 27395 7979 27432 27433
refl 27390
law 27435
subst 27392 27385 7979 27434 27436
+ 1 27387
= 27388 27438
refl 27386
law 27440
subst 27439 2422 51 6402 27441
subst 27389 27390 7980 27437 27442
spec 6414 7979 6420
subst 27384 27386 7980 27443 27444
refl 27335
law 27446
subst 27383 27333 7980 27445 27447
subst 27339 27340 27285 27381 27448
spec 6437 7980 8040
subst 27283 27335 27285 27449 27450
subst 27283 27285 27099 27332 27451
* 249 7161
* 6384 2436
= 27454 6435
refl 27453
law 27456
subst 27455 7161 7980 8056 27457
* 1 2436
= 27103 27459
refl 27101
law 27461
subst 27460 208 249 7379 27462
subst 27277 27453 27278 27458 27463
subst 27277 27278 27099 27452 27464
refl 27102
law 27466
subst 27276 27101 27099 27465 27467
subst 27106 27258 27107 27275 27468
subst 27106 27107 27100 27257 27469
subst 27105 27102 27100 27470 27467
+ 51 7978
* 6382 27472
+ 51 6384
+ 51 27279
* 27474 27475
= 27476 1
+ 1 27284
+ 51 27478
+ 27472 27479
+ 5 27286
+ 51 27481
+ 27475 27482
= 27483 1
+ 7978 27479
+ 51 27485
+ 27279 27482
+ 51 27487
= 27488 249
= 27487 1
+ 6639 27479
+ 1 27491
+ 637 27482
+ 5 27493
= 27494 8
= 27493 1
+ 6639 27478
+ 51 27497
+ 637 27481
+ 51 27499
= 27500 249
= 27499 1
spec 8082 27284 8088
subst 27502 27302 27097 27309 27503
refl 27498
law 27505
subst 27501 27497 27097 27504 27506
spec 27153 27478 27154
subst 27496 27498 27123 27507 27508
refl 27492
law 27510
subst 27495 27491 27123 27509 27511
spec 27311 27479 27312
subst 27490 27492 27124 27512 27513
subst 27490 27124 27099 27125 27514
refl 27486
law 27516
subst 27489 27485 27099 27515 27517
+ 27475 1
+ 51 27310
= 27519 27520
spec 6388 7978 6389
spec 27521 27479 27522
subst 27484 27486 27100 27518 27523
* 51 27472
* 249 27472
+ 27525 27526
* 51 27475
* 6384 27475
+ 27528 27529
= 27530 1
+ 27472 27526
+ 27475 27529
= 27533 27519
= 27529 1
+ 1 27093
+ 27472 27536
+ 5 27108
+ 27475 27538
= 27539 1
+ 7978 27536
+ 51 27541
+ 27279 27538
+ 51 27543
= 27544 249
= 27543 1
+ 6639 27536
+ 1 27547
+ 637 27538
+ 5 27549
= 27550 8
spec 8082 27093 8088
refl 27548
law 27553
subst 27551 27547 27284 27552 27554
spec 27311 27536 27312
subst 27546 27548 27478 27555 27556
refl 27542
law 27558
subst 27545 27541 27478 27557 27559
spec 27521 27536 27522
subst 27540 27542 27479 27560 27561
* 1 27472
+ 27525 27563
* 5 27475
+ 27528 27565
= 27566 1
+ 27472 27563
+ 27475 27565
= 27569 27519
= 27565 1
+ 52 27353
+ 7999 27355
= 27573 1
+ 1 27353
+ 5 27355
= 27576 8
refl 27575
law 27578
subst 27577 27353 27093 27362 27579
+ 1 27355
= 27573 27581
refl 27572
law 27583
subst 27582 52 1 8003 27584
subst 27574 27575 27536 27580 27585
spec 8009 7978 8011
subst 27571 27572 27536 27586 27587
refl 27568
law 27589
subst 27570 27563 27536 27588 27590
+ 1 27565
= 27566 27592
= 27528 1
+ 2422 27394
+ 2422 27396
= 27596 1
+ 51 27394
+ 51 27396
= 27599 249
refl 27598
law 27601
subst 27600 27394 7978 27423 27602
= 27596 27427
refl 27595
law 27605
subst 27604 2422 51 6402 27606
subst 27597 27598 27472 27603 27607
spec 6414 7978 6420
subst 27594 27595 27472 27608 27609
refl 27564
law 27611
subst 27593 27525 27472 27610 27612
subst 27567 27568 27537 27591 27613
spec 6437 27472 8040
subst 27535 27564 27537 27614 27615
subst 27535 27537 27479 27562 27616
refl 27532
law 27618
subst 27534 27526 27479 27617 27619
+ 1 27529
= 27530 27621
refl 27527
law 27623
subst 27622 27525 27472 27610 27624
subst 27531 27532 27480 27620 27625
* 27474 1
+ 55 6435
= 27627 27628
spec 6438 249 6439
spec 27629 27472 27630
subst 27477 27527 27480 27626 27631
subst 27477 27480 27100 27524 27632
* 208 1
s 27634
* 6382 27635
* 27474 27090
= 27637 27627
= 27090 1
+ 7978 51
+ 27279 51
= 27641 1
+ 1 8058
spec 25376 6639 25378
+ 1 8103
+ 5 8105
= 27646 8
refl 27645
law 27648
subst 27647 8103 8058 8104 27649
spec 27311 51 27312
subst 27642 27645 27643 27650 27651
subst 27642 27643 27472 27644 27652
s 7978
= 1 27641
+ 7978 0
s 27656
+ 27279 0
s 27658
= 27659 208
add0 7978
law 27661
refl 27657
law 27663
subst 27660 27656 7978 27662 27664
addS 7978 0
law 27666
subst 27642 27657 27654 27665 27667
refl 27640
law 27669
subst 27655 27640 27654 27668 27670
= 27090 208
= 27089 1
* 249 1
* 6384 5
= 27675 1
+ 55 6639
+ 256 637
= 27678 8001
refl 27677
law 27680
subst 27679 55 1 3043 27681
spec 6437 1 8040
subst 27676 27677 7978 27682 27683
= 27089 64
refl 27634
law 27686
subst 27685 208 249 7379 27687
subst 27673 27674 7978 27684 27688
refl 27635
law 27690
subst 27672 27634 7978 27689 27691
subst 27639 27654 27640 27671 27692
subst 27639 27640 27472 27653 27693
refl 27636
law 27695
subst 27638 27635 27472 27694 27696
* 1 27090
= 27091 27698
s 208
= 7873 1
+ 249 51
+ 6384 51
= 27703 1
+ 51 6472
+ 51 7354
= 27706 249
refl 27705
law 27708
subst 27707 6472 249 7353 27709
spec 6387 51 7986
subst 27704 27705 6382 27710 27711
s 249
= 1 27703
+ 249 0
s 27715
+ 6384 0
s 27717
= 27718 208
add0 249
law 27720
refl 27716
law 27722
subst 27719 27715 249 27721 27723
addS 249 0
law 27725
subst 27704 27716 27713 27724 27726
refl 27702
law 27728
subst 27714 27702 27713 27727 27729
= 7873 208
refl 27700
law 27732
subst 27731 208 249 7379 27733
subst 27701 27713 27702 27730 27734
subst 27701 27702 6382 27712 27735
* 27700 27635
refl 27737
law 27738
subst 27699 27700 6382 27736 27739
subst 27092 27636 27473 27697 27740
subst 27092 27473 27100 27633 27741
subst 27092 27100 27102 27471 27742
subst 27087 208 5 27088 27743
mp 27081 27082 27744
intro 27745
mp 27078 2795 27746
intro 27747
gen 27748
mp 211 27072 27749
intro 27750
dne 27751
intro 27752
gen 27753
mp 645 27070 27754
intro 27755
imp 625 89
all 27757
= 22692 17
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
imp 901 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
* 208 5
spec 507 27769 2795
spec 27768 17 27770
imp 909 89
all 27772
imp 27773 89
spec 27772 1 2795
imp 22699 909
* 674 1
+ 27777 5
= 27778 271
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
imp 20553 27783
imp 27784 89
imp 27785 20562
all 27786
= 618 291
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 281 27792
imp 27793 89
= 291 283
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
imp 281 27799
imp 27800 89
imp 27794 27801
all 27802
all 27803
spec 629 127 2795
spec 27804 17 27805
spec 27787 5 27806
spec 27776 1 27807
mp 625 27808 2795
mp 290 27775 27809
intro 27810
mp 27774 2795 27811
intro 27812
gen 27813
mp 27758 27771 27814
intro 27815
dne 27816
gen 27817
gen 27818
gen 27819
mp 636 27756 27820
intro 27821
mp 624 2795 22838
intro 27823
dne 27824
mp 281 2795 27825
mp 622 2795 2795
intro 27827
intro 27828
mp 624 2795 27829
intro 27830
dne 27831
spec 753 1 2795
= 1 22851
subst 27834 618 142 2795 22859
subst 3492 618 283 22860 27835
mp 284 27833 27836
intro 27837
mp 755 2795 27838
intro 27839
gen 27840
mp 621 27832 27841
intro 27842
dne 27843
mp 287 27826 27844
intro 27845
intro 27846
gen 27847
gen 27848
gen 27849
gen 27850
mp 630 27822 27851
intro 27852
imp 7908 602
imp 253 27854
all 27855
imp 27856 606
imp 27857 89
imp 27858 89
imp 253 27859
imp 27860 89
imp 27861 89
all 27862
imp 27863 89
imp 614 27864
all 27865
imp 1625 602
imp 253 27867
all 27868
imp 27869 215
imp 27870 89
imp 27871 89
imp 253 27872
imp 27873 89
imp 27874 89
all 27875
imp 27876 89
ind 614
= 59 183
imp 27879 89
all 27880
imp 27881 89
imp 1625 27882
imp 253 27883
all 27884
imp 117 89
imp 27885 27886
imp 27887 89
imp 27888 89
imp 489 27889
imp 27890 89
spec 27875 208 2795
mp 489 2795 26358
spec 196 0 2795
spec 5158 1 5159
spec 5157 0 27895
mp 253 27896 2795
mp 1625 27897 2795
mp 1907 27894 27898
intro 27899
dne 27900
intro 27901
intro 27902
gen 27903
mp 27885 2795 27904
mp 117 27905 22674
intro 27906
mp 27888 27893 27907
intro 27908
mp 27891 27892 27909
intro 27910
mp 27877 27878 27911
imp 4801 602
imp 253 27913
all 27914
imp 27915 6968
imp 27916 89
imp 27917 89
imp 253 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
* 5 183
= 249 27924
imp 27925 89
all 27926
imp 27927 89
* 17 315
= 59 27929
imp 27930 89
all 27931
imp 27932 89
imp 7908 27933
imp 253 27934
all 27935
= 128 27924
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 27936 27941
imp 27942 89
imp 27943 89
imp 27928 27944
imp 27945 89
spec 27921 8050 2795
spec 573 1 2795
spec 572 6 27948
mp 253 27949 2795
spec 489 5 2795
mp 15793 27950 27951
mp 27928 2795 27952
= 1 183
imp 27954 89
spec 6066 183 6068
imp 661 709
imp 253 27957
spec 27958 1 2795
mp 253 27959 2795
spec 246 17 13726
spec 224 183 8206
mp 7908 27962 2795
mp 27955 27963 2795
mp 494 27961 27964
mp 598 27960 27965
mp 602 27956 27966
mp 27933 2795 27967
intro 27968
= 64 27924
spec 27931 5 2795
= 3519 27929
subst 2378 1 183 2795 3758
* 1 315
= 495 27974
spec 66 183 2795
spec 27975 5 27976
subst 27972 183 1 27973 27977
mp 27970 27971 27978
intro 27979
mp 27933 2795 27980
intro 27981
mp 27955 27969 27982
intro 27983
dne 27984
intro 27985
intro 27986
gen 27987
mp 27936 2795 27988
= 8 27924
imp 27990 89
all 27991
imp 27992 89
spec 8403 1 8404
spec 23531 8050 27994
mp 136 27995 2795
spec 593 1 2795
spec 592 6 27997
mp 15793 27998 27951
mp 27993 27996 27999
mp 27940 27989 28000
intro 28001
mp 27943 27953 28002
intro 28003
mp 27946 27947 28004
intro 28005
intro 28006
mp 136 2795 2795
intro 28008
intro 28009
mp 607 2795 28010
intro 28011
dne 28012
mp 136 28007 28013
intro 28014
mp 605 2795 2795
intro 28016
intro 28017
mp 607 2795 28018
intro 28019
dne 28020
mp 605 28015 28021
intro 28022
mp 608 2795 2795
intro 28024
intro 28025
mp 610 2795 28026
intro 28027
dne 28028
mp 608 28023 28029
intro 28030
mp 610 2795 9535
intro 28032
dne 28033
mp 253 28031 28034
intro 28035
mp 611 28036 2795
mp 27923 2795 28037
intro 28038
gen 28039
mp 613 2795 28040
intro 28041
dne 28042
intro 28043
gen 28044
mp 27866 27912 28045
gen 28046
mp 616 27853 28047
intro 28048
+ 11016 1
= 28050 69
imp 28051 89
all 28052
imp 28053 89
= 25 11016
imp 28055 89
all 28056
imp 28057 89
= 128 10989
imp 28059 89
all 28060
imp 28061 89
+ 10989 1
= 28063 5
imp 28064 89
all 28065
imp 28066 89
imp 28067 136
imp 28062 28068
spec 23532 7999 23533
spec 28069 59 28070
= 5 7999
spec 23388 7999 23389
= 1 11016
refl 7999
law 28075
subst 28074 7999 5 6850 28076
mp 28072 28073 28077
mp 28058 28071 28078
= 28063 163
imp 28080 89
all 28081
imp 28082 89
imp 253 28083
imp 7036 28084
= 162 1101
imp 28086 89
all 28087
imp 28088 89
imp 123 28089
imp 7040 28090
all 28091
spec 6962 5 6963
spec 28092 51 28093
spec 28085 1 28094
mp 6932 28095 6974
mp 253 28096 2795
mp 28054 28079 28097
intro 28098
gen 28099
gen 28100
mp 594 28049 28101
intro 28102
= 1103 646
imp 28104 89
all 28105
imp 28106 89
* 127 64
= 28108 69
spec 28105 64 2795
* 142 3508
= 28111 1
* 575 5
* 1101 17
= 28114 3519
refl 28113
law 28116
subst 28115 575 17 2795 28117
= 1 28114
spec 12761 5 13517
subst 28119 28113 28108 28120 28117
subst 28112 28113 69 28118 28121
mp 28109 28110 28122
intro 28123
mp 28107 2795 28124
intro 28125
gen 28126
mp 578 2795 28127
intro 28128
dne 28129
intro 28130
gen 28131
gen 28132
gen 28133
mp 587 28103 28134
intro 28135
+ 2422 1
= 28137 69
imp 28138 89
all 28139
imp 28140 89
= 28137 5
imp 28142 89
all 28143
imp 28144 89
imp 28145 253
imp 2426 28146
spec 5158 2422 5159
spec 28147 59 28148
= 51 2422
imp 6081 253
spec 125 51 2795
spec 28151 2422 28152
mp 28150 28153 8170
mp 2426 28149 28154
= 28137 163
imp 28156 89
all 28157
imp 28158 89
imp 253 28159
imp 782 28160
= 12173 1101
imp 28162 89
all 28163
imp 28164 89
imp 123 28165
imp 657 28166
all 28167
spec 23601 5 23602
spec 28168 51 28169
spec 28161 1 28170
mp 566 28171 2795
mp 253 28172 2795
mp 28141 28155 28173
intro 28174
intro 28175
gen 28176
gen 28177
mp 574 28136 28178
intro 28179
= 51 263
imp 28181 89
all 28182
imp 28183 89
imp 28184 89
imp 261 28185
imp 28186 89
= 51 283
imp 28188 89
all 28189
imp 28190 89
imp 28191 89
imp 281 28192
imp 28193 89
s 5902
+ 28195 1
= 28196 297
imp 28197 89
all 28198
imp 28199 89
+ 302 5902
= 51 28201
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
imp 28200 28206
imp 28207 89
imp 28194 28208
imp 530 28209
all 28210
all 28211
imp 28187 89
imp 28212 28213
imp 28214 89
imp 28215 89
imp 28187 28216
imp 28217 89
imp 28218 89
all 28219
imp 28220 89
spec 559 51 2795
s 2422
= 255 28223
imp 28224 89
all 28225
imp 28226 89
* 1 28223
+ 28228 51
= 51 28229
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
imp 28227 28234
imp 28235 89
* 183 51
s 28237
= 7 28238
imp 28239 89
all 28240
imp 28241 89
* 1 28238
+ 28243 5
= 51 28244
imp 28245 89
all 28246
imp 28247 89
imp 28248 89
imp 28242 28249
imp 28250 89
+ 7518 1
* 295 51
s 28253
= 28252 28254
imp 28255 89
all 28256
imp 28257 89
* 1 28254
+ 28259 5230
= 51 28260
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
imp 28258 28265
imp 28266 89
imp 28251 28267
imp 530 28268
all 28269
all 28270
imp 28236 89
imp 28271 28272
imp 28273 89
imp 28274 89
imp 28236 28275
imp 28276 89
spec 28219 51 2795
= 6333 28223
spec 28225 0 2795
= 1 28223
= 28223 1
= 28223 208
refl 28223
law 28284
subst 28283 2422 51 6402 28285
subst 28282 254 6337 6353 28286
subst 28281 28223 6337 28287 28285
subst 6336 6337 28223 28288 6365
mp 28279 28280 28289
intro 28290
mp 28227 2795 28291
* 0 28223
+ 28293 51
= 51 28294
spec 28231 0 2795
= 1 28294
= 28294 1
+ 0 51
spec 3 51 2795
= 28294 6472
= 28293 1
* 0 6337
spec 49 6337 2795
= 28293 48
refl 28293
law 28306
subst 28305 28223 6337 28287 28307
subst 28302 28303 0 28304 28308
refl 28294
law 28310
subst 28301 28293 0 28309 28311
subst 28298 28299 51 28300 28312
subst 28297 28294 51 28313 28311
mp 28295 28296 28314
intro 28315
mp 28233 28292 28316
intro 28317
mp 28236 2795 28318
mp 28271 2795 22111
mp 28236 28320 28318
intro 28321
mp 28274 28319 28322
intro 28323
mp 28277 28278 28324
intro 28325
mp 28221 28222 28326
intro 28327
gen 28328
mp 562 28180 28329
intro 28330
imp 1591 89
all 28332
imp 28333 89
imp 14067 89
all 28335
imp 28336 89
+ 16230 5
= 28338 142
imp 28339 89
all 28340
imp 28341 89
imp 28342 89
imp 2857 28343
imp 28344 89
imp 28345 89
all 28346
spec 507 1 2795
spec 506 17 28348
+ 4287 1
= 28350 345
imp 28351 89
imp 13725 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
+ 318 1
= 28361 271
imp 28362 89
imp 25587 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 28368 89
all 28369
imp 28370 89
spec 28369 1 2795
imp 871 28340
imp 28373 89
spec 28355 5 2795
mp 28339 23051 2795
intro 28376
mp 28374 28375 28377
intro 28378
mp 28357 28372 28379
intro 28380
mp 28371 2795 28381
intro 28382
gen 28383
mp 28341 2795 28384
intro 28385
dne 28386
intro 28387
mp 28342 2795 2795
intro 28389
intro 28390
mp 28344 2795 28391
intro 28392
dne 28393
mp 28342 28388 28394
intro 28395
mp 2857 2795 2795
intro 28397
intro 28398
mp 28344 2795 28399
intro 28400
dne 28401
mp 2857 28396 28402
intro 28403
mp 28345 28404 2795
mp 28360 2795 28405
intro 28406
gen 28407
mp 28347 28349 28408
intro 28409
dne 28410
subst 28337 208 5 27088 28411
mp 28334 2795 28412
intro 28413
gen 28414
mp 211 27072 28415
intro 28416
dne 28417
intro 28418
gen 28419
gen 28420
mp 526 28331 28421
intro 28422
= 496 183
imp 28424 89
all 28425
imp 28426 89
imp 28427 89
imp 494 28428
imp 28429 89
imp 28430 89
all 28431
imp 28432 89
imp 506 28433
all 28434
= 28338 0
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 2857 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
ind 506
+ 58 0
= 28447 0
imp 28448 89
all 28449
imp 28450 89
imp 28451 89
imp 489 28452
imp 28453 89
spec 28443 0 2795
* 208 0
+ 28456 0
= 28457 0
spec 28449 0 2795
* 6 0
+ 28460 0
= 28461 1
mul0 208
law 28463
add0 28456
law 28465
subst 28462 28456 0 28464 28466
mp 28458 28459 28467
intro 28468
mp 28451 27893 28469
intro 28470
mp 28454 28455 28471
intro 28472
mp 28445 28446 28473
+ 856 5
= 28475 315
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
imp 13725 28480
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
mp 500 2795 2795
intro 28486
intro 28487
mp 502 2795 28488
intro 28489
dne 28490
+ 22889 5
= 28492 317
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
imp 25587 28497
imp 28498 89
imp 28499 89
all 28500
imp 28501 89
= 6 315
imp 28503 89
= 7807 317
imp 28505 89
all 28506
imp 28507 89
+ 856 183
= 28509 315
imp 28510 89
all 28511
imp 28512 89
imp 28513 89
imp 28508 28514
imp 28515 89
spec 28500 6 2795
imp 26384 89
imp 28518 7903
imp 2935 28519
spec 225 6 2795
spec 28520 315 28521
mp 22060 28522 2795
mp 28504 28523 2795
mp 28508 2795 28524
+ 495 6
= 28526 183
spec 28511 1 2795
+ 318 183
= 28529 1
s 496
s 22881
= 28532 208
refl 28531
law 28534
subst 28533 496 17 2795 28535
addS 495 5
law 28537
subst 28530 28531 183 28536 28538
mp 28527 28528 28539
intro 28540
mp 28513 28525 28541
intro 28542
mp 28516 28517 28543
intro 28544
mp 28502 2795 28545
intro 28546
+ 856 0
= 28548 315
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
imp 16164 28553
imp 28554 89
spec 28500 0 2795
spec 489 127 2795
mp 16164 2795 28557
* 315 208
+ 28559 0
= 28560 183
spec 28550 208 2795
+ 23297 0
= 28563 1
+ 495 315
= 23144 1
+ 64 1
+ 64 183
= 28567 28568
refl 6
law 28570
subst 27954 6 315 2795 28571
refl 315
law 28573
subst 3995 315 6 28572 28574
+ 58 6
refl 28576
law 28577
subst 28569 6 315 28575 28578
subst 28566 28526 183 28539 28579
mulS 315 1
law 28581
add0 28559
law 28583
subst 28564 28559 28565 28582 28584
subst 28564 28565 183 28580 28585
mp 28561 28562 28586
intro 28587
mp 28552 28558 28588
intro 28589
mp 28555 28556 28590
intro 28591
mp 28502 2795 28592
intro 28593
mp 28504 28547 28594
intro 28595
dne 28596
mp 28502 2795 28597
intro 28598
gen 28599
mp 499 28491 28600
intro 28601
dne 28602
intro 28603
mp 502 2795 23035
intro 28605
dne 28606
mp 494 28604 28607
mp 28485 2795 28608
intro 28609
gen 28610
mp 505 2795 28611
intro 28612
dne 28613
intro 28614
gen 28615
mp 28435 28474 28616
gen 28617
mp 508 28423 28618
intro 28619
gen 15801
mp 490 28620 28621
intro 28622
spec 213 1 2795
mp 207 28624 14595
intro 28625
gen 28626
mp 485 28623 28627
intro 28628
imp 414 16425
all 28630
all 28631
imp 2857 16425
imp 414 16476
imp 253 28634
all 28635
imp 28636 89
imp 2215 28637
imp 28638 89
imp 28639 89
imp 219 28640
imp 28641 89
imp 28642 89
imp 253 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 462 28648
imp 253 28649
imp 414 28650
all 28651
spec 28652 208 2795
spec 28633 1 28653
mp 2853 28654 2915
gen 28655
intro 28656
all 28633
imp 28631 28658
all 28659
imp 1911 480
all 28661
ind 28631
mp 28662 28663 2949
imp 464 89
imp 28665 89
imp 253 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
imp 28671 89
imp 107 470
imp 28673 89
imp 28674 89
imp 253 28675
imp 28676 89
spec 16421 1 2795
mp 107 2795 3733
imp 16473 89
imp 28680 89
imp 253 28681
imp 28682 89
imp 28683 89
all 28684
imp 28685 89
spec 28684 1 2795
mp 462 6218 2795
intro 28688
mp 28665 9533 28689
intro 28690
mp 28668 28687 28691
intro 28692
mp 28686 2795 28693
intro 28694
intro 28695
intro 28696
gen 28697
mp 466 16626 28698
intro 28699
mp 469 28679 28700
intro 28701
mp 28674 9533 28702
intro 28703
mp 28677 28678 28704
intro 28705
mp 16423 2795 28706
intro 28707
imp 598 28640
imp 28709 89
imp 28710 89
imp 253 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
imp 414 16488
imp 253 28717
all 28718
imp 28719 89
imp 9673 28720
imp 28721 89
imp 28722 89
imp 219 28723
imp 28724 89
imp 28725 89
imp 253 28726
imp 28727 89
imp 28728 89
all 28729
imp 28730 89
imp 2215 28731
imp 253 28732
imp 512 28733
spec 28734 1 2795
mp 414 28735 2795
mp 253 28736 2795
mp 462 28737 2795
imp 661 28723
imp 28739 89
imp 28740 89
imp 253 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
spec 28744 1 2795
imp 136 123
imp 672 28748
spec 139 5 22298
spec 28749 17 28750
mp 219 28751 2795
= 128 315
imp 28753 89
all 28754
imp 28755 89
imp 2935 136
imp 28756 28757
spec 23532 6 23533
spec 28758 17 28759
mp 7931 28760 7945
mp 1004 28761 2795
mp 672 28752 28762
mp 598 2795 28763
mp 2215 2795 2795
mp 28636 28765 2795
intro 28766
mp 28639 28764 28767
intro 28768
mp 28710 9533 28769
intro 28770
mp 28713 28747 28771
intro 28772
intro 28773
mp 28636 2795 2795
intro 28775
intro 28776
mp 28638 2795 28777
intro 28778
dne 28779
mp 28636 28774 28780
intro 28781
intro 28765
intro 28783
mp 28638 2795 28784
intro 28785
dne 28786
mp 2215 28782 28787
intro 28788
mp 28639 2795 2795
intro 28790
intro 28791
mp 28641 2795 28792
intro 28793
dne 28794
mp 28639 28789 28795
intro 28796
mp 28641 2795 16644
intro 28798
dne 28799
mp 219 28797 28800
intro 28801
mp 28642 2795 2795
intro 28803
intro 28804
mp 28644 2795 28805
intro 28806
dne 28807
mp 28642 28802 28808
intro 28809
mp 28644 2795 9535
intro 28811
dne 28812
mp 253 28810 28813
intro 28814
mp 28645 28815 2795
mp 28746 2795 28816
intro 28817
gen 28818
mp 28647 28738 28819
intro 28820
dne 28821
intro 28822
mp 462 2795 2795
intro 28824
intro 28825
mp 464 2795 28826
intro 28827
dne 28828
mp 462 28823 28829
intro 28830
mp 464 2795 6220
intro 28832
dne 28833
mp 414 28831 28834
intro 28835
mp 28665 2795 2795
intro 28837
intro 28838
mp 28667 2795 28839
intro 28840
dne 28841
mp 28665 28836 28842
intro 28843
mp 28667 2795 9535
intro 28845
dne 28846
mp 253 28844 28847
intro 28848
mp 28668 28849 2795
mp 28716 2795 28850
intro 28851
gen 28852
mp 28670 2795 28853
intro 28854
dne 28855
mp 16423 2795 28856
intro 28857
mp 28672 28708 28858
intro 28859
dne 28860
intro 28861
intro 28862
intro 28863
imp 1570 28733
spec 28865 1 2795
mp 512 28866 3805
intro 28867
gen 28868
mp 28652 28864 28869
intro 28870
gen 28871
intro 28872
gen 28873
mp 28660 28664 28874
mp 28632 28657 28875
gen 28876
gen 28877
mp 483 28629 28878
intro 28879
+ 9314 1
= 28881 7354
imp 28882 89
all 28883
imp 28884 89
= 15362 18
imp 28886 89
all 28887
imp 28888 89
imp 28889 23529
all 28890
spec 181 5 2795
spec 28891 1 28892
spec 179 51 28893
= 184 7354
imp 28895 89
all 28896
imp 28897 89
= 28881 183
imp 28899 89
all 28900
imp 28901 89
+ 7678 1
= 28903 315
imp 28904 89
all 28905
imp 28906 89
= 28903 5
imp 28908 89
all 28909
imp 28910 89
imp 2935 28911
imp 28907 28912
+ 7683 1
= 28914 17
imp 28915 89
all 28916
imp 28917 89
= 28914 5
imp 28919 89
all 28920
imp 28921 89
imp 123 28922
imp 28918 28923
all 28924
spec 140 7354 2795
spec 28925 6 28926
spec 28913 6472 28927
= 7354 6
imp 26387 28911
spec 125 7354 2795
spec 28930 6 28931
subst 27954 6 6384 26398 28571
subst 26387 6384 6 28933 26385
mp 28929 28932 28934
mp 28902 28928 28935
= 7 7354
imp 28937 89
all 28938
imp 28939 89
spec 6768 6472 6773
mp 188 28941 2795
= 208 6472
spec 7347 6472 7348
subst 7355 6472 249 7353 7370
subst 7346 249 6472 28945 7379
mp 28943 28944 28946
mp 28940 28942 28947
mp 28898 28936 28948
mp 28885 28894 28949
intro 28950
gen 28951
gen 28952
mp 248 28880 28953
intro 28954
= 236 235
= 235 5192
imp 28957 13777
imp 6936 28958
= 5192 236
imp 28960 1551
imp 23529 28961
all 28962
spec 241 5 2795
spec 28963 17 28964
spec 28959 1 28965
mp 672 28966 6972
* 127 6
= 1 28968
refl 235
law 28970
subst 28969 235 236 2795 28971
mp 28956 28967 28972
subst 1657 5 17 28973 3752
mp 37 2795 28974
intro 28975
= 5192 235
imp 28977 16068
imp 147 28978
= 12712 236
imp 28980 14356
imp 8396 28981
all 28982
spec 241 17 2795
spec 28983 5 28984
spec 28979 1 28985
mp 132 28986 2795
mp 237 28987 2795
mp 37 2795 28988
intro 28989
mp 6967 28976 28990
intro 28991
dne 28992
intro 28993
gen 28994
gen 28995
gen 28996
mp 245 28955 28997
intro 28998
= 8050 0
= 142 143
= 1 7688
refl 7686
law 29003
subst 29002 7686 127 7692 29004
subst 29001 0 1 3759 29005
subst 4907 128 17 2795 29006
intro 29007
= 28567 0
= 13088 0
imp 29010 206
spec 233 64 2795
spec 29011 1 29012
+ 3508 5
= 29014 1
= 1 27924
mulS 1 5
law 29017
refl 8050
law 29019
subst 29016 8050 28567 29018 29020
subst 29015 8050 0 2795 29021
mp 29009 29013 29022
mp 206 29008 29023
intro 29024
+ 28968 8050
+ 28968 0
= 29026 29027
+ 1 27924
= 29029 6360
= 27924 0
imp 29030 29031
+ 1 27929
= 29033 13
= 27929 5
imp 29034 29035
all 29036
spec 46 8050 2795
spec 29037 0 29038
spec 29032 28968 29039
+ 9263 27924
= 29041 1
* 128 6
* 15242 183
= 29044 1
* 127 183
= 29046 1
+ 9263 0
= 1 29048
add0 28968
law 29050
refl 29027
law 29052
subst 29049 29027 28968 29051 29053
= 1 9263
refl 28968
law 29056
subst 29055 28968 17049 2795 29057
subst 29047 28968 29027 29054 29058
* 1 183
= 29044 29060
refl 29043
law 29062
subst 29061 128 17 2795 29063
subst 29045 17049 29027 29059 29064
+ 5230 127
+ 64 29066
+ 1 29067
= 1 29044
* 9315 6384
+ 5 142
* 29071 9270
= 29072 1
+ 1 64
+ 29074 29066
+ 26625 1
+ 5 13088
= 29076 29077
spec 22 64 23990
spec 29078 29066 29079
* 1 6384
* 127 6384
+ 29081 29082
* 5 9270
+ 29084 9271
= 29085 1
+ 29074 29082
+ 26625 9271
= 29088 29076
= 9271 1
+ 127 5230
spec 7680 5230 7681
+ 10989 163
= 9280 1
+ 127 163
= 9284 143
refl 29095
law 29097
subst 29096 163 5230 5243 29098
= 9280 7663
spec 53 127 2795
refl 29093
law 29102
subst 29100 10989 127 29101 29103
subst 29094 29095 29091 29099 29104
* 142 249
+ 9279 1103
= 29106 29107
spec 26692 51 26693
spec 29108 5 29109
subst 29090 29093 29091 29105 29110
subst 29090 29091 29066 29092 29111
refl 29087
law 29113
subst 29089 29082 29066 29112 29114
+ 1 9271
= 29085 29116
= 29084 1
+ 52 64
+ 7999 3508
+ 1 3508
= 29120 29121
refl 29119
law 29123
subst 29122 52 1 8003 29124
spec 8009 5 8011
subst 29118 29119 29074 29125 29126
refl 29083
law 29128
subst 29117 29081 29074 29127 29129
subst 29086 29087 29075 29115 29130
* 29071 1
+ 59 1103
= 29132 29133
spec 79 127 24102
spec 29134 6384 29135
subst 29073 29083 29075 29131 29136
subst 29073 29075 29068 29080 29137
* 9315 6
* 29071 183
= 29140 29132
refl 29139
law 29142
subst 29141 6 6384 26398 29143
spec 7680 1 7681
subst 29061 128 9315 29145 29063
subst 29045 29139 29070 29144 29146
subst 29045 29070 29068 29138 29147
subst 29069 29043 29068 29148 29063
+ 29066 29074
+ 9266 26625
= 29151 1
+ 64 127
+ 1 29153
+ 5230 29154
+ 3508 142
+ 5 29156
+ 1397 29157
= 29158 1
+ 5230 29153
+ 1 29160
+ 1397 29156
+ 5 29162
= 29163 8
+ 1397 13088
+ 3508 7507
= 29165 29166
spec 26797 64 26798
spec 29167 127 29168
refl 29161
law 29170
subst 29164 29160 29067 29169 29171
spec 26797 1 26798
spec 25854 29153 29173
subst 29159 29161 29068 29172 29174
+ 127 29074
+ 5230 29176
+ 142 26625
+ 1397 29178
= 29179 7507
= 29178 1
+ 127 64
+ 1 29182
+ 142 3508
+ 5 29184
= 29185 8
spec 7680 64 7681
refl 29183
law 29188
subst 29186 29182 29153 29187 29189
spec 18774 64 24419
subst 29181 29183 29154 29190 29191
refl 29177
law 29193
subst 29180 29176 29154 29192 29194
+ 9266 1
+ 1397 143
= 29196 29197
+ 1030 5
+ 29199 1
= 29200 26794
all 29201
spec 23 5230 2795
spec 29202 127 29203
spec 29198 29074 29204
subst 29152 29177 29155 29195 29205
subst 29152 29155 29068 29175 29206
+ 29066 8050
+ 9266 27924
= 29209 29196
= 27924 1
= 27924 59
subst 29212 6 6384 26398 29020
subst 29211 29081 29074 29127 29213
refl 29208
law 29215
subst 29210 8050 29074 29214 29216
= 29041 29029
= 9263 1
= 9263 1103
subst 29220 6 6384 26398 29057
subst 29219 29082 29066 29112 29221
refl 29026
law 29223
subst 29218 28968 29066 29222 29224
subst 29042 29208 29150 29217 29225
subst 29042 29150 29068 29207 29226
subst 29042 29068 29043 29149 29227
subst 29042 29043 29027 29065 29228
mp 29028 29040 29229
mp 29000 29025 29230
mp 16068 2795 29231
intro 29232
gen 29233
mp 131 2795 29234
intro 29235
dne 29236
intro 29237
intro 29238
gen 29239
gen 29240
gen 29241
mp 242 28999 29242
intro 29243
+ 5 208
= 29245 0
= 208 0
imp 29246 29247
imp 232 29248
all 29249
= 6360 0
imp 29251 1902
ind 232
mp 29252 29253 14590
= 9 0
nz 8
law 29256
s 18
= 29258 1
+ 17 6
= 1 29260
addS 5 1
law 29262
refl 29245
law 29264
subst 29261 29245 9 29263 29265
subst 29259 29245 0 2795 29266
mp 29255 29257 29267
intro 29268
dne 29269
intro 29270
intro 29271
gen 29272
mp 29250 29254 29273
gen 29274
mp 234 29244 29275
intro 29276
spec 6771 1 6772
spec 2937 5 29278
spec 4265 1 4266
mp 123 29280 2795
mp 202 29281 2795
mp 201 29279 29282
mp 219 29283 2795
mp 7261 7262 29284
intro 29285
dne 29286
intro 29287
intro 29288
gen 29289
gen 29290
mp 230 29277 29291
intro 29292
mp 207 28624 2795
spec 2502 1 2795
+ 317 5
= 29296 1
= 1 148
refl 150
law 29299
subst 29298 150 17 2795 29300
subst 1638 17 150 29301 4008
= 29296 143
+ 51 9315
+ 127 208
+ 142 6
= 1 29306
= 29306 1
+ 142 6384
= 29309 1
+ 51 15242
= 29311 249
refl 18770
law 29313
subst 29312 128 9315 29145 29314
+ 142 249
+ 51 143
= 29316 29317
spec 24411 51 24412
spec 29318 1 29319
subst 29310 18770 29304 29315 29320
= 29306 143
refl 29305
law 29323
subst 29322 208 249 7379 29324
subst 29308 18769 29304 29321 29325
subst 29307 29305 29304 29326 29324
+ 7649 1
+ 7651 5
= 29329 1
+ 7651 1
= 29331 29317
spec 6388 127 6389
spec 29332 1 29333
subst 29330 18770 29304 29315 29334
= 29296 13
refl 316
law 29337
subst 29336 315 7649 7702 29338
subst 29297 29328 29304 29335 29339
subst 29297 29304 29305 29327 29340
subst 29303 208 5 27088 29341
subst 29297 150 17 29302 29342
mp 2928 29295 29343
intro 29344
mp 2504 2795 29345
intro 29346
gen 29347
mp 211 29294 29348
intro 29349
dne 29350
mp 2931 2795 29351
intro 29352
= 127 128
subst 29354 0 1 3759 18556
subst 2634 25 5 2795 29355
mp 37 2795 29356
intro 29357
dne 29358
mp 2931 2795 29359
intro 29360
mp 207 29353 29361
intro 29362
dne 29363
mp 2931 2795 29364
intro 29365
gen 29366
mp 122 2795 29367
intro 29368
dne 29369
intro 29370
intro 29371
gen 29372
gen 29373
mp 226 29293 29374
intro 29375
= 8 183
imp 29377 89
all 29378
imp 29379 89
imp 2430 29380
all 29381
imp 221 29382
all 29383
imp 112 89
imp 29385 1625
all 29386
ind 221
mp 112 2795 2943
intro 29389
dne 29390
intro 29391
gen 29392
mp 29387 29388 29393
spec 189 17 5335
spec 6969 1 2795
imp 920 16186
spec 190 17 2795
spec 29397 1 29398
mp 136 29399 2795
subst 6650 208 5 27088 29400
mp 2931 2795 29401
intro 29402
mp 606 29396 29403
mp 598 29395 29404
subst 4801 208 5 27088 29405
mp 13646 2795 29406
intro 29407
gen 29408
mp 211 29294 29409
intro 29410
dne 29411
mp 29380 2795 29412
intro 29413
spec 112 6 2795
subst 7908 0 1 3759 29415
mp 29380 2795 29416
intro 29417
mp 207 29414 29418
intro 29419
dne 29420
intro 29421
gen 29422
intro 29423
gen 29424
mp 29384 29394 29425
mp 222 29376 29426
intro 29427
imp 29247 89
= 6 208
imp 29430 89
all 29431
imp 29432 89
imp 29429 29433
imp 213 29434
all 29435
imp 1902 89
= 0 208
imp 29438 89
all 29439
imp 29440 89
imp 29437 29441
ind 213
mp 1902 2795 3771
intro 29444
dne 29445
intro 29446
mp 29442 29443 29447
= 208 208
spec 29431 1 2795
refl 208
law 29451
mp 29449 29450 29452
intro 29453
intro 29454
intro 29455
gen 29456
mp 29436 29448 29457
mp 214 29428 29458
intro 29459
mp 201 29279 2795
spec 125 1 2795
spec 124 5 29462
subst 1657 5 1 2795 3752
mp 2378 29463 29464
mp 219 29461 29465
mp 7261 7262 29466
intro 29467
intro 29468
gen 29469
gen 29470
mp 205 29460 29471
intro 29472
nz 1
law 29474
= 29245 7358
+ 1 6
= 29477 6360
= 6 0
imp 29478 29479
+ 1 183
= 29481 13
= 183 5
imp 29482 29483
all 29484
spec 46 208 2795
spec 29485 0 29486
spec 29480 5 29487
= 29260 1
= 1 9321
refl 7358
law 29491
subst 29490 7358 5 14944 29492
subst 26369 5 7358 29493 2795
+ 17 6384
= 29495 1
+ 17 249
= 29497 26378
spec 24259 51 24260
spec 29498 1 29499
subst 29496 6386 26366 26376 29500
= 29260 25
subst 29502 208 249 7379 29265
subst 29489 25375 26366 29501 29503
subst 29489 26366 7 26403 29504
subst 29489 7 7358 29494 29505
mp 29476 29488 29506
mp 29247 29475 29507
mp 89 2795 29508
intro 29509
gen 29510
mp 194 2795 29511
intro 29512
dne 29513
intro 29514
gen 29515
mp 197 29473 29516
intro 29517
spec 6764 1 2795
+ 315 5
= 29520 208
= 1 150
refl 25
law 29523
subst 29522 25 5 2795 29524
subst 1657 5 25 29525 3752
= 29520 1
+ 51 42
s 25
s 150
= 1 29530
= 29530 1
+ 42 51
+ 20049 51
= 29534 1
+ 1 9270
spec 25376 17 25378
+ 1 9314
+ 5 7678
= 29539 8
refl 29538
law 29541
subst 29540 9314 9270 9318 29542
+ 20049 1
= 29544 24257
spec 22 17 23990
spec 29545 51 29546
subst 29535 29538 29536 29543 29547
subst 29535 29536 29528 29537 29548
s 42
= 1 29534
+ 42 0
s 29552
+ 20049 0
s 29554
= 29555 208
add0 42
law 29557
refl 29553
law 29559
subst 29556 29552 42 29558 29560
addS 42 0
law 29562
subst 29535 29553 29550 29561 29563
refl 29533
law 29565
subst 29551 29533 29550 29564 29566
= 29530 208
refl 29529
law 29569
subst 29568 25 42 20080 29570
subst 29532 29550 29533 29567 29571
subst 29532 29533 29528 29549 29572
subst 29531 29529 29528 29573 29570
+ 7649 5
= 29575 1
+ 51 150
= 29577 249
refl 26378
law 29579
subst 29578 25 42 20080 29580
= 29328 18770
spec 6388 17 6389
spec 29582 1 29583
subst 29576 26378 29528 29581 29584
= 29520 13
refl 184
law 29587
subst 29586 183 9270 9335 29588
subst 29527 26377 29528 29585 29589
subst 29527 29528 29529 29574 29590
subst 29521 25 5 29526 29591
mp 185 29519 29592
intro 29593
mp 6766 2795 29594
intro 29595
gen 29596
mp 122 2795 29597
intro 29598
dne 29599
intro 29600
gen 29601
gen 29602
mp 191 29518 29603
intro 29604
spec 145 1 2795
+ 128 5
= 29607 18
= 15362 128
= 15242 127
imp 29609 29610
= 21585 8
= 21584 5
imp 29612 29613
all 29614
spec 40 128 2795
spec 29615 17 29616
spec 29611 5 29617
+ 15242 17
= 29619 1
+ 1 20049
+ 148 5
= 1 29622
= 29622 1
+ 18732 5
= 29625 1
+ 5 9315
spec 32 127 24275
+ 17 15242
= 29629 25
refl 24257
law 29631
subst 29630 128 9315 29145 29632
+ 18732 1
+ 17 143
= 29634 29635
spec 23949 127 23950
spec 29636 1 29637
subst 29626 24257 29627 29633 29638
subst 29626 29627 29621 29628 29639
= 29622 13
refl 174
law 29642
subst 29641 150 20049 20361 29643
subst 29624 29544 29621 29640 29644
subst 29623 174 29621 29645 29643
+ 9315 5
+ 29071 17
= 29648 1
+ 1 150
+ 5 148
= 29651 8
refl 29650
law 29653
subst 29652 150 20049 20361 29654
+ 29071 1
= 29656 18773
spec 22 127 23990
spec 29657 5 29658
subst 29649 29650 29621 29655 29659
= 29619 42
refl 29607
law 29662
subst 29661 128 9315 29145 29663
subst 29620 29647 29621 29660 29664
subst 29620 29621 174 29646 29665
subst 29620 174 18 2795 29666
mp 29608 29618 29667
mp 129 29606 29668
intro 29669
mp 147 2795 29670
intro 29671
gen 29672
mp 177 2795 29673
intro 29674
dne 29675
intro 29676
gen 29677
gen 29678
gen 29679
mp 182 29605 29680
intro 29681
= 7590 161
imp 29683 89
all 29684
imp 29685 89
= 7602 1294
imp 29687 89
all 29688
imp 29689 89
+ 5230 1103
+ 1294 29691
= 29692 161
spec 29688 29691 2795
+ 1397 64
+ 2300 29695
= 29696 1244
= 1 23843
refl 764
law 29699
subst 29698 764 142 2795 29700
subst 2707 142 764 29701 16332
* 23843 5
+ 1397 29703
+ 2300 29704
* 23843 1
= 29705 29706
= 1 15242
refl 128
law 29709
subst 29708 128 17 2795 29710
subst 1638 17 128 29711 4008
= 29705 1
+ 5230 1030
+ 5887 29714
+ 64 29715
* 764 128
* 23843 15242
= 1 29718
= 29718 1
+ 5 345
* 29721 9315
+ 17 271
* 29723 29071
= 29724 1
+ 64 5230
+ 5887 1030
+ 29726 29727
+ 3508 1397
+ 1139 10015
+ 29729 29730
= 29731 1
+ 5230 29727
+ 64 29733
+ 1397 29730
+ 3508 29735
= 29736 13088
+ 1397 17839
+ 1139 7507
= 29738 29739
spec 26797 5887 26798
spec 29740 1030 29741
refl 29734
law 29743
subst 29737 29733 29715 29742 29744
+ 29729 1
= 29746 29166
spec 24739 5230 24740
spec 29747 29727 29748
subst 29732 29734 29716 29745 29749
* 5 9315
* 345 9315
+ 29751 29752
* 17 29071
* 271 29071
+ 29754 29755
= 29756 1
+ 29726 29752
+ 29729 29755
= 29759 29746
= 29755 1
+ 348 1294
+ 394 2300
= 29763 1
+ 5887 1294
+ 1139 2300
= 29766 17839
refl 29765
law 29768
subst 29767 1294 1030 12431 29769
+ 1 2300
= 29763 29771
refl 29762
law 29773
subst 29772 348 5887 12690 29774
subst 29764 29765 29727 29770 29775
spec 15642 1 15643
spec 9305 127 29777
subst 29761 29762 29727 29776 29778
refl 29758
law 29780
subst 29760 29752 29727 29779 29781
+ 1 29755
= 29756 29783
= 29754 1
+ 59 5230
+ 69 1397
= 29787 7508
refl 29786
law 29789
subst 29788 59 64 3522 29790
spec 17076 1 17077
spec 72 127 29792
subst 29785 29786 29726 29791 29793
refl 29753
law 29795
subst 29784 29751 29726 29794 29796
subst 29757 29758 29728 29782 29797
* 29723 1
+ 70 396
= 29799 29800
* 150 1
+ 575 59
= 29802 29803
all 29804
spec 80 5 2795
spec 29805 345 29806
spec 29801 9315 29807
subst 29725 29753 29728 29798 29808
subst 29725 29728 29716 29750 29809
* 29721 128
* 29723 15242
= 29812 29799
refl 29811
law 29814
subst 29813 128 9315 29145 29815
* 1 15242
= 29718 29817
spec 20147 5 20148
refl 29717
law 29820
subst 29818 764 29721 29819 29821
subst 29720 29811 29722 29816 29822
subst 29720 29722 29716 29810 29823
subst 29719 29717 29716 29824 29821
+ 5887 5230
+ 64 29826
+ 1030 29827
+ 1139 1397
+ 3508 29829
+ 10015 29830
= 29831 1
+ 1030 29826
+ 64 29833
+ 10015 29829
+ 3508 29835
= 29836 13088
= 29835 1
+ 1030 5230
+ 5887 29839
+ 10015 1397
+ 1139 29841
= 29842 17839
+ 10015 1
+ 1 10015
= 29844 29845
spec 15 1030 2795
spec 29846 5230 29847
refl 29840
law 29849
subst 29843 29839 29714 29848 29850
+ 10015 17839
+ 1139 29844
= 29852 29853
+ 12740 8
+ 12740 1
+ 5 29856
= 29855 29857
all 29858
spec 34 1030 2795
spec 29859 5887 29860
spec 29854 5230 29861
subst 29838 29840 29715 29851 29862
refl 29834
law 29864
subst 29837 29833 29715 29863 29865
+ 10015 13088
+ 3508 29844
= 29867 29868
spec 29859 64 29860
spec 29869 29826 29870
subst 29832 29834 29716 29866 29871
* 764 1
+ 5230 29873
+ 1030 29874
+ 10015 29704
= 29876 29844
= 29704 1
+ 64 5887
+ 5230 29879
+ 3508 1139
+ 1397 29881
= 29882 1
+ 5230 5887
+ 64 29884
+ 1397 1139
+ 3508 29886
= 29887 13088
spec 7509 5887 7510
refl 29885
law 29890
subst 29888 29884 29826 29889 29891
spec 29167 5887 29168
subst 29883 29885 29827 29892 29893
= 29704 7507
= 29703 1
* 29721 1
* 29723 5
= 29898 1
+ 59 348
+ 69 394
= 29901 1
+ 64 348
+ 3508 394
= 29904 13088
refl 29903
law 29906
subst 29905 348 5887 12690 29907
= 29901 15611
refl 29900
law 29910
subst 29909 59 64 3522 29911
subst 29902 29903 29879 29908 29912
spec 29801 1 29807
subst 29899 29900 29879 29913 29914
= 29703 64
refl 29873
law 29917
subst 29916 764 29721 29819 29918
subst 29896 29897 29879 29915 29919
refl 29874
law 29921
subst 29895 29873 29879 29920 29922
subst 29878 29880 29827 29894 29923
refl 29875
law 29925
subst 29877 29874 29827 29924 29926
+ 1 29704
= 29705 29928
+ 1294 29874
refl 29930
law 29931
subst 29929 1294 1030 12431 29932
subst 29713 29875 29828 29927 29933
subst 29713 29828 29716 29872 29934
subst 29713 29716 29717 29825 29935
subst 29707 128 17 29712 29936
subst 29697 764 142 29702 29937
mp 29693 29694 29938
intro 29939
mp 29690 2795 29940
intro 29941
gen 29942
mp 131 2795 29943
intro 29944
dne 29945
mp 29686 2795 29946
intro 29947
gen 29948
mp 146 2795 29949
intro 29950
dne 29951
intro 29952
intro 29953
gen 29954
gen 29955
gen 29956
gen 29957
mp 173 29682 29958
intro 29959
+ 18729 1
= 29961 148
imp 29962 89
all 29963
imp 29964 89
+ 1297 1
= 29966 18729
imp 29967 89
all 29968
imp 29969 89
+ 18729 8
= 29971 148
spec 29968 8 2795
+ 1297 18
= 29974 9315
+ 23843 1
= 29974 29976
= 29974 1
+ 5 18765
+ 1 29979
+ 764 128
+ 23843 15242
= 1 29982
= 29982 1
+ 29721 9315
+ 29723 29071
= 29986 1
+ 1 18765
+ 5 29988
spec 32 18765 24275
+ 345 9315
+ 5 29991
+ 271 29071
+ 17 29993
= 29994 25
= 29993 1
+ 1 18729
+ 5 1297
= 29998 8
spec 20147 127 20148
refl 29997
law 30001
subst 29999 18729 18765 30000 30002
+ 291 8
+ 5 15556
= 30004 30005
all 30006
spec 34 345 2795
spec 30007 1 30008
spec 18752 127 30009
subst 29996 29997 29988 30003 30010
refl 29992
law 30012
subst 29995 29991 29988 30011 30013
+ 29723 1
+ 17 7058
= 30015 30016
spec 23949 345 23950
spec 30017 9315 30018
subst 29987 29992 29989 30014 30019
subst 29987 29989 29980 29990 30020
+ 29721 128
+ 29723 15242
= 30023 30015
refl 30022
law 30025
subst 30024 128 9315 29145 30026
+ 1 15242
= 29982 30028
refl 29981
law 30030
subst 30029 764 29721 29819 30031
subst 29984 30022 29985 30027 30032
subst 29984 29985 29980 30021 30033
subst 29983 29981 29980 30034 30031
+ 18765 13
+ 142 271
+ 30037 15305
= 30038 1
+ 1 29721
+ 127 30040
+ 5 29723
+ 142 30042
= 30043 1
+ 127 29721
+ 1 30045
+ 142 29723
+ 5 30047
= 30048 8
+ 142 25
= 30050 29635
spec 24411 5 24412
spec 30051 345 30052
refl 30046
law 30054
subst 30049 30045 29979 30053 30055
spec 18774 29721 24419
subst 30044 30046 29980 30056 30057
+ 345 13
+ 127 30059
+ 271 15305
+ 142 30061
= 30062 143
= 30061 1
+ 1 764
+ 5 23843
= 30066 8
refl 30065
law 30068
subst 30067 764 29721 29819 30069
spec 18752 5 30009
subst 30064 30065 30040 30070 30071
refl 30060
law 30073
subst 30063 30059 30040 30072 30074
+ 30037 1
+ 142 7058
= 30076 30077
= 15373 24408
all 30079
spec 23 127 2795
spec 30080 345 30081
spec 30078 13 30082
subst 30039 30060 30041 30075 30083
subst 30039 30041 29980 30058 30084
+ 18765 8
+ 30037 18
= 30087 30076
refl 30086
law 30089
subst 30088 8 13 15327 30090
+ 1 18
= 29974 30092
refl 29971
law 30094
subst 30093 18729 18765 30000 30095
subst 29978 30086 30036 30091 30096
subst 29978 30036 29980 30085 30097
subst 29978 29980 29981 30035 30098
subst 29977 128 17 29712 30099
subst 29975 764 142 29702 30100
mp 29972 29973 30101
intro 30102
mp 29970 2795 30103
intro 30104
gen 30105
mp 131 2795 30106
intro 30107
dne 30108
mp 29965 2795 30109
intro 30110
gen 30111
mp 146 2795 30112
intro 30113
dne 30114
intro 30115
intro 30116
gen 30117
gen 30118
gen 30119
gen 30120
mp 160 29960 30121
intro 30122
= 18772 17
spec 4148 8 2795
+ 345 18
= 30126 1
= 30126 13
= 1 21584
subst 30129 15242 127 2795 21714
subst 3719 127 15242 30130 11632
+ 1 29071
+ 21584 5
= 1 30133
= 30133 1
+ 21877 5
= 30136 1
+ 5 7679
spec 32 142 24275
+ 17 764
= 30140 25
spec 9276 1 9277
refl 18773
law 30143
subst 30141 143 7679 30142 30144
+ 21877 1
+ 17 4146
= 30146 30147
spec 23949 142 23950
spec 30148 1 30149
subst 30137 18773 30138 30145 30150
subst 30137 30138 30132 30139 30151
= 30133 13
spec 9276 5 9277
refl 15362
law 30155
subst 30153 15242 29071 30154 30156
subst 30135 29656 30132 30152 30157
subst 30134 15362 30132 30158 30156
+ 142 13
+ 345 15305
= 30161 1
+ 5 21584
= 30163 8
refl 30028
law 30165
subst 30164 15242 29071 30154 30166
spec 18753 1 18754
spec 24410 5 30168
subst 30162 30028 30132 30167 30169
= 30126 4146
refl 18772
law 30172
subst 30171 8 13 15327 30173
subst 30127 30160 30132 30170 30174
subst 30127 30132 15362 30159 30175
subst 30128 15242 127 30131 30176
subst 30127 128 17 29712 30177
mp 30124 30125 30178
intro 30179
mp 4150 2795 30180
intro 30181
gen 30182
mp 131 2795 30183
intro 30184
dne 30185
mp 23529 2795 30186
intro 30187
gen 30188
mp 131 2795 30189
intro 30190
dne 30191
intro 30192
intro 30193
gen 30194
gen 30195
gen 30196
mp 141 30123 30197
intro 30198
= 7358 1
spec 121 0 2795
= 9321 1
subst 30202 5 1 2795 14944
mp 30200 30201 30203
intro 30204
intro 30205
gen 30206
gen 30207
mp 126 30199 30208
intro 30209
= 6472 208
spec 115 51 2795
= 1 6
subst 30213 208 249 7379 29452
subst 7356 249 208 30214 7353
mp 30211 30212 30215
intro 30216
gen 30217
mp 118 30210 30218
intro 30219
spec 110 1 2795
mp 3 30221 14287
intro 30222
gen 30223
mp 113 30220 30224
intro 30225
= 6360 1
spec 105 0 2795
mp 30227 30228 7362
intro 30229
gen 30230
mp 108 30226 30231
intro 30232
= 16994 0
spec 100 0 2795
mp 30234 30235 16997
intro 30236
gen 30237
mp 103 30233 30238
intro 30239
spec 95 1 2795
mp 56 30241 3043
intro 30242
gen 30243
mp 98 30240 30244
intro 30245
spec 90 51 2795
mp 53 30247 8003
intro 30248
gen 30249
mp 93 30246 30250
intro 30251
* 69 208
* 17 236
= 30253 30254
imp 84 30255
all 30256
* 59 0
* 5 16994
= 30258 30259
ind 84
* 69 0
= 30262 1
= 8423 70
refl 14576
law 30265
subst 30264 0 16994 17000 30266
= 1 8423
mul0 5
law 30269
subst 30268 14576 0 30270 30266
subst 3739 14576 30259 30267 30271
mul0 59
law 30273
subst 30263 0 30259 30272 30274
mp 30260 30261 30275
* 646 6
= 30277 1
+ 82 69
* 646 5
+ 30280 646
= 30281 1
+ 83 69
+ 27012 646
= 30284 1
* 17 17045
* 127 17046
= 30287 575
mulS 5 1
law 30289
subst 17050 236 17045 30290 17084
refl 30286
law 30292
subst 30288 17045 236 30291 30293
= 1 30287
* 127 513
+ 27012 575
= 30296 30297
spec 17846 59 17847
spec 30298 5 30299
subst 30295 30286 30283 30300 30293
subst 30285 30286 30254 30294 30301
= 30281 26182
refl 30279
law 30304
subst 30303 82 83 2795 30305
subst 30282 30283 30254 30302 30306
mulS 69 1
law 30308
subst 30278 30279 30254 30307 30309
intro 30310
gen 30311
mp 30257 30276 30312
gen 30313
gen 30314
mp 87 30252 30315
intro 30316
* 15337 5
= 30318 1
* 1 18
* 5 15337
= 30321 1
+ 3519 64
+ 5230 3508
= 30324 1
+ 70 64
+ 163 3508
= 30327 1584
spec 66 1 2795
spec 65 5 30329
refl 30326
law 30331
subst 30328 64 59 30330 30332
= 30324 29121
spec 65 17 30329
refl 30323
law 30336
subst 30334 3519 70 30335 30337
subst 30325 30326 77 30333 30338
* 5 128
+ 5230 59
= 30340 30341
spec 73 17 8010
spec 30342 5 30343
subst 30322 30323 77 30339 30344
* 15337 1
* 1 15337
= 30346 30347
spec 66 18 2795
spec 30348 1 30349
subst 30319 30320 77 30345 30350
gen 30351
gen 30352
gen 30353
mp 81 30317 30354
intro 30355
* 17 29245
+ 69 235
= 30357 30358
imp 72 30359
all 30360
* 5 6360
+ 59 14576
= 30362 30363
ind 72
* 17 7358
= 30366 1
= 69 1
+ 59 0
+ 69 0
= 30370 513
refl 30369
law 30372
subst 30371 0 14576 30271 30373
= 1 30370
add0 59
law 30376
subst 30375 30369 59 30377 30373
subst 30368 30369 30363 30374 30378
= 30366 70
refl 30362
law 30381
subst 30380 6360 1 7362 30382
subst 30367 59 30363 30379 30383
mp 30364 30365 30384
* 127 29260
= 30386 1
* 17 9
* 127 29258
= 30389 1
+ 68 17
* 127 18
+ 30392 127
= 30393 1
+ 71 17
+ 646 163
+ 30396 127
= 30397 1
+ 70 17
+ 69 30399
+ 163 127
+ 646 30401
= 30402 1571
mulS 17 1
law 30404
subst 28969 235 30399 30405 28971
refl 30400
law 30407
subst 30403 30399 235 30406 30408
+ 30396 1
+ 646 1584
= 30410 30411
+ 14338 1
+ 1536 8
= 30413 30414
all 30415
spec 23 69 2795
spec 30416 70 30417
spec 30412 17 30418
subst 30398 30400 30358 30409 30419
= 30393 9315
refl 30391
law 30422
subst 30421 68 71 2795 30423
subst 30394 30395 30358 30420 30424
mulS 17 8
law 30426
subst 30390 30391 30358 30425 30427
= 30386 575
refl 30357
law 30430
subst 30429 29245 9 29263 30431
subst 30387 30388 30358 30428 30432
intro 30433
gen 30434
mp 30361 30385 30435
gen 30436
gen 30437
mp 75 30356 30438
intro 30439
= 236 27769
imp 65 30441
all 30442
= 16994 48
ind 65
= 14576 1
subst 30446 0 48 16022 16997
mp 30444 30445 30447
* 6 17
= 1 30449
spec 62 1 2795
spec 61 5 30451
refl 27769
law 30453
subst 30450 27769 17048 30452 30454
subst 17088 59 64 2795 17090
subst 17047 17048 27769 30455 30456
subst 17051 17045 27769 30457 30290
intro 30458
gen 30459
mp 30443 30448 30460
gen 30461
mp 67 30440 30462
intro 30463
* 6 208
+ 236 208
= 30465 30466
imp 61 30467
all 30468
+ 16994 0
= 28456 30470
ind 61
= 28460 1
+ 14576 0
= 1 30474
add0 16994
law 30476
refl 30470
law 30478
subst 30475 30470 16994 30477 30479
subst 3739 16994 30470 30480 17000
subst 30473 0 30470 30481 28464
mp 30471 30472 30482
* 183 6
= 30484 1
+ 16227 183
= 30486 1
+ 60 6
+ 69 5
+ 30489 183
= 30490 1
+ 60 5
s 30492
+ 30489 17
s 30494
= 30495 1
+ 17045 1
s 30497
+ 17046 5
s 30499
= 30500 1
+ 17045 208
+ 17046 6
= 30503 29477
refl 30502
law 30505
subst 30504 17045 236 30291 30506
= 1 30503
addS 17045 1
law 30509
subst 30508 30502 30498 30510 30506
subst 30501 30502 30466 30507 30511
= 30495 208
+ 30489 1
+ 513 5
= 30514 30515
+ 734 1
+ 1571 5
= 30517 30518
all 30519
spec 29 59 2795
spec 30520 1 30521
spec 30516 5 30522
refl 30493
law 30524
subst 30513 30492 30497 30523 30525
subst 30496 30498 30466 30512 30526
addS 60 5
law 30528
subst 30491 30493 30466 30527 30529
= 30486 29481
subst 30531 58 60 2795 28578
subst 30487 30488 30466 30530 30532
mulS 6 1
law 30534
subst 30485 28576 30466 30533 30535
intro 30536
gen 30537
mp 30469 30483 30538
gen 30539
mp 63 30464 30540
intro 30541
* 51 208
= 30543 208
imp 56 30544
all 30545
* 51 0
= 30547 0
ind 56
mul0 51
law 30550
mp 30548 30549 30551
* 51 6
= 30553 1
+ 55 51
+ 256 51
= 30556 1
+ 55 0
s 30558
+ 256 0
s 30560
= 30561 1
subst 7372 55 1 2795 7374
= 30561 208
add0 55
law 30565
refl 30559
law 30567
subst 30564 30558 55 30566 30568
subst 30562 7342 208 30563 30569
addS 55 0
law 30571
subst 30557 30559 208 30570 30572
mulS 51 1
law 30574
subst 30554 30555 208 30573 30575
intro 30576
gen 30577
mp 30546 30552 30578
mp 57 30542 30579
intro 30580
= 7999 1
+ 16994 1
+ 14576 5
= 30584 1
= 30584 13
refl 30583
law 30587
subst 30586 16994 0 16997 30588
subst 30585 2 1 14287 30589
mulS 1 0
law 30591
subst 30582 30583 1 30590 30592
gen 30593
mp 54 30581 30594
intro 30595
* 0 208
= 30597 0
imp 49 30598
all 30599
= 2416 0
ind 49
mp 30601 30602 8156
* 0 6
= 30604 1
+ 48 0
+ 1912 0
= 30607 1
add0 48
law 30609
subst 30608 48 0 2795 30610
mulS 0 1
law 30612
subst 30605 30606 0 30611 30613
intro 30614
gen 30615
mp 30600 30603 30616
mp 50 30596 30617
intro 30618
= 128 25
imp 30620 16068
= 143 8
imp 30622 14356
all 30623
spec 40 17 2795
spec 30624 5 30625
spec 30621 1 30626
= 150 1
= 20049 1
spec 14 5 7352
subst 30629 13 8 30630 2795
subst 30628 42 8 30631 20080
mp 36 30627 30632
intro 30633
gen 30634
gen 30635
gen 30636
mp 47 30619 30637
intro 30638
+ 17 208
= 30640 29245
imp 30641 37
imp 38 30642
all 30643
= 7358 6360
imp 30645 119
ind 38
subst 30202 6360 1 7362 2795
subst 1552 7358 1 30648 29493
intro 30649
mp 30646 30647 30650
= 29529 9
inj 25 8
law 30653
+ 127 6
= 30655 1
subst 30656 29245 9 29263 2795
= 1 30655
addS 17 1
law 30659
refl 30640
law 30661
subst 30658 30640 29529 30660 30662
subst 29532 30640 9 30657 30663
mp 30652 30654 30664
mp 36 2795 30665
intro 30666
intro 30667
gen 30668
mp 30644 30651 30669
gen 30670
gen 30671
mp 41 30639 30672
intro 30673
+ 127 18
= 30675 1
+ 15337 5
= 30677 1
+ 15305 1
+ 15422 1
= 30680 24661
spec 23949 17 23950
spec 30681 1 30682
= 30677 13
spec 9316 5 9317
refl 19
law 30686
subst 30684 18 15305 30685 30687
subst 30678 30679 31 30683 30688
= 1 30677
+ 15337 1
= 30691 24660
spec 18791 5 18792
spec 30692 1 30693
subst 30690 19 20 30694 30687
subst 30676 19 31 30689 30695
gen 30696
gen 30697
gen 30698
mp 35 30674 30699
intro 30700
+ 17 13
+ 150 17
= 1 30703
spec 18791 1 18792
spec 23948 5 30705
refl 26
law 30707
subst 30704 26 30702 30706 30708
= 30675 128
refl 20
law 30711
subst 30710 8 13 15327 30712
subst 30676 30702 26 30709 30713
subst 30678 20 26 30714 30694
gen 30715
gen 30716
gen 30717
mp 30 30701 30718
intro 30719
+ 18 208
+ 17 29245
= 30721 30722
imp 21 30723
all 30724
+ 8 0
+ 5 6360
= 30726 30727
ind 21
+ 18 0
= 30730 1
= 18 25
= 1 7358
refl 6360
law 30734
subst 30733 6360 1 7362 30735
refl 8
law 30737
subst 30732 1 6360 30736 30738
add0 8
law 30740
subst 30731 8 30727 30739 30741
mp 30728 30729 30742
+ 15337 6
= 30744 1
s 19
s 30677
= 30747 1
s 20
s 30675
= 30750 1
+ 17 9
+ 127 29258
= 30753 128
refl 30752
law 30755
subst 30754 9 29245 29266 30756
= 1 30753
addS 17 8
law 30759
subst 30758 30752 30749 30760 30756
subst 30751 30752 30722 30757 30761
= 30747 208
refl 30746
law 30764
subst 30763 19 20 2795 30765
subst 30748 30749 30722 30762 30766
addS 18 1
law 30768
subst 30745 30746 30722 30767 30769
intro 30770
gen 30771
mp 30725 30743 30772
gen 30773
gen 30774
mp 24 30720 30775
intro 30776
= 29245 26361
imp 14 30778
all 30779
= 6360 2
ind 14
= 1 15363
refl 2
law 30784
subst 30783 2 1 14287 30785
subst 30200 1 2 30786 7362
mp 30781 30782 30787
s 13
= 1 26364
spec 11 1 2795
spec 10 5 30791
subst 30790 26361 30789 30792 26408
= 29258 208
refl 9
law 30795
subst 30794 8 13 2795 30796
subst 29259 30789 26361 30793 30797
subst 29489 9 26361 30798 29263
intro 30799
gen 30800
mp 30780 30788 30801
gen 30802
mp 16 30777 30803
intro 30804
+ 6 208
s 29245
= 30806 30807
imp 10 30808
all 30809
+ 208 0
= 30811 7357
ind 10
+ 6 0
= 30814 1
subst 29430 1 6360 30736 29452
add0 208
law 30817
subst 30815 208 7357 30816 30818
mp 30812 30813 30819
+ 183 6
= 30821 1
s 7
s 26367
= 30824 1
s 9
s 29258
= 30827 208
refl 30826
law 30829
subst 30828 9 29245 29266 30830
= 30824 208
refl 30823
law 30833
subst 30832 7 9 2795 30834
subst 30825 30826 30807 30831 30835
addS 6 1
law 30837
subst 30822 30823 30807 30836 30838
intro 30839
gen 30840
mp 30810 30820 30841
gen 30842
mp 12 30805 30843
intro 30844
+ 0 208
= 30846 208
imp 3 30847
all 30848
= 8151 0
ind 3
mp 30850 30851 8153
+ 0 6
= 30853 1
s 2
s 15363
= 30856 208
refl 30855
law 30858
subst 30857 2 1 2795 30859
addS 0 1
law 30861
subst 30854 30855 208 30860 30862
intro 30863
gen 30864
mp 30849 30852 30865
mp 4 30845 30866"
run_cmd OrderPrimePA.PeanisMeta.Checked.install ``target ``certificate `OrderPrimeIsoReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ OrderPrimePA.Peanis.Derives .pa [] target :=
  (OrderPrimePA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : OrderPrimePA.Peanis.Env) : OrderPrimePA.Peanis.Holds ρ target :=
  OrderPrimePA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ OrderPrimePA.Peanis.Derives .pa [] .bot := OrderPrimePA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  OrderPrimePA.Peanis.export_negative verified OrderPrimePA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) :=
  OrderPrimePA.Peanis.export_correct verified OrderPrimePA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end OrderPrimeIsoReplay
