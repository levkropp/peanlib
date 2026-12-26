-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatWeakReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatWeakPA.Peanis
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

end FermatWeakPA.Peanis



namespace FermatWeakPA.Peanis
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

end FermatWeakPA.Peanis



namespace FermatWeakPA.Peanis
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

end FermatWeakPA.Peanis



namespace FermatWeakPA.Peanis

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

end FermatWeakPA.Peanis



namespace FermatWeakPA.Peanis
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

end FermatWeakPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatWeakPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatWeakPA.Peanis.Term.var
  | "z" => some ``FermatWeakPA.Peanis.Term.zero
  | "s" => some ``FermatWeakPA.Peanis.Term.succ
  | "+" => some ``FermatWeakPA.Peanis.Term.add
  | "*" => some ``FermatWeakPA.Peanis.Term.mul
  | "bot" => some ``FermatWeakPA.Peanis.Form.bot
  | "=" => some ``FermatWeakPA.Peanis.Form.eq
  | "in" => some ``FermatWeakPA.Peanis.Form.mem
  | "imp" => some ``FermatWeakPA.Peanis.Form.imp
  | "all" => some ``FermatWeakPA.Peanis.Form.allN
  | "allS" => some ``FermatWeakPA.Peanis.Form.allS
  | "refl" => some ``FermatWeakPA.Peanis.Law.refl
  | "inj" => some ``FermatWeakPA.Peanis.Law.injective
  | "nz" => some ``FermatWeakPA.Peanis.Law.nonzero
  | "add0" => some ``FermatWeakPA.Peanis.Law.addZero
  | "addS" => some ``FermatWeakPA.Peanis.Law.addSucc
  | "mul0" => some ``FermatWeakPA.Peanis.Law.mulZero
  | "mulS" => some ``FermatWeakPA.Peanis.Law.mulSucc
  | "?" => some ``FermatWeakPA.Peanis.Proof.hole
  | "hyp" => some ``FermatWeakPA.Peanis.Proof.hyp
  | "law" => some ``FermatWeakPA.Peanis.Proof.law
  | "intro" => some ``FermatWeakPA.Peanis.Proof.intro
  | "mp" => some ``FermatWeakPA.Peanis.Proof.app
  | "dne" => some ``FermatWeakPA.Peanis.Proof.dne
  | "gen" => some ``FermatWeakPA.Peanis.Proof.genN
  | "genS" => some ``FermatWeakPA.Peanis.Proof.genS
  | "spec" => some ``FermatWeakPA.Peanis.Proof.specN
  | "specS" => some ``FermatWeakPA.Peanis.Proof.specS
  | "subst" => some ``FermatWeakPA.Peanis.Proof.subst
  | "ind" => some ``FermatWeakPA.Peanis.Proof.ind
  | "comp" => some ``FermatWeakPA.Peanis.Proof.comp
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

elab "fermat_weak_pa_table% " table:str : term => readTable constructorName table.getString

end FermatWeakPA.Peanis.Export



namespace FermatWeakPA.PeanisMeta.Direct
open FermatWeakPA.Peanis Lean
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
  | term (t : FermatWeakPA.Peanis.Term)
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

def termM : FermatWeakPA.Peanis.Term → M Expr
  | .var n => do aM ``FermatWeakPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatWeakPA.Peanis.Term.zero
  | .succ x => do aM ``FermatWeakPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatWeakPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatWeakPA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatWeakPA.PeanisMeta.Direct

open FermatWeakPA.Peanis Lean
namespace FermatWeakPA.PeanisMeta.Checked
open FermatWeakPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatWeakPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatWeakPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatWeakPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatWeakPA.PeanisMeta.Checked

namespace FermatWeakPA.PeanisMeta.Checked
open FermatWeakPA.Peanis Lean Direct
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
end FermatWeakPA.PeanisMeta.Checked



namespace FermatWeakReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatWeakPA.Peanis.Form :=
  fermat_weak_pa_table% "v n5
z
= 0 1
bot
imp 2 3
v n4
= 5 1
imp 6 3
v n3
= 8 1
imp 9 3
s 1
s 11
v n0
+ 12 13
v n1
* 11 15
s 16
= 14 17
imp 18 3
all 19
imp 20 3
v n2
* 13 17
+ 23 11
= 22 24
imp 25 3
all 26
imp 27 3
imp 28 3
imp 21 29
imp 30 3
s 22
+ 32 13
v n11
= 33 34
imp 35 3
all 36
imp 37 3
s 15
+ 39 13
* 32 8
s 41
= 40 42
imp 43 3
all 44
imp 45 3
* 13 42
+ 47 15
= 5 48
imp 49 3
all 50
imp 51 3
imp 52 3
imp 46 53
imp 54 3
v n10
* 15 56
s 57
+ 58 13
s 32
* 60 8
s 61
= 59 62
imp 63 3
all 64
imp 65 3
* 13 62
+ 67 57
= 5 68
imp 69 3
all 70
imp 71 3
imp 72 3
imp 66 73
imp 74 3
imp 55 75
imp 38 76
all 77
all 78
s 0
+ 80 13
v n9
s 82
* 83 15
s 84
= 81 85
imp 86 3
all 87
imp 88 3
* 13 85
+ 90 0
= 22 91
imp 92 3
all 93
imp 94 3
imp 95 3
imp 89 96
imp 97 3
imp 98 3
imp 79 99
imp 100 3
imp 101 3
imp 31 102
imp 103 3
imp 104 3
all 105
imp 106 3
imp 107 3
all 108
imp 109 3
* 15 82
s 111
+ 112 13
= 113 62
imp 114 3
all 115
imp 116 3
+ 67 111
= 5 118
imp 119 3
all 120
imp 121 3
imp 122 3
imp 117 123
imp 124 3
imp 55 125
imp 38 126
all 127
all 128
s 5
+ 130 13
= 131 85
imp 132 3
all 133
imp 134 3
+ 90 5
= 22 136
imp 137 3
all 138
imp 139 3
imp 140 3
imp 135 141
imp 142 3
imp 143 3
imp 129 144
imp 145 3
imp 146 3
imp 31 147
imp 148 3
imp 149 3
all 150
imp 151 3
imp 152 3
all 153
imp 154 3
v n8
* 15 156
s 157
+ 158 13
= 159 62
imp 160 3
all 161
imp 162 3
+ 67 157
= 5 164
imp 165 3
all 166
imp 167 3
imp 168 3
imp 163 169
imp 170 3
imp 55 171
imp 38 172
all 173
all 174
s 8
+ 176 13
= 177 85
imp 178 3
all 179
imp 180 3
+ 90 8
= 22 182
imp 183 3
all 184
imp 185 3
imp 186 3
imp 181 187
imp 188 3
imp 189 3
imp 175 190
imp 191 3
imp 192 3
imp 31 193
imp 194 3
imp 195 3
all 196
imp 197 3
imp 198 3
all 199
imp 200 3
+ 22 15
= 202 13
imp 203 3
imp 201 204
imp 155 205
imp 110 206
imp 10 207
imp 7 208
imp 4 209
all 210
all 211
all 212
all 213
all 214
all 215
= 0 5
= 0 8
imp 218 3
imp 217 219
imp 220 3
imp 203 221
imp 201 222
imp 155 223
imp 110 224
imp 10 225
imp 7 226
imp 4 227
all 228
all 229
all 230
all 231
all 232
all 233
imp 216 234
imp 234 216
imp 236 3
imp 235 237
imp 238 3
v n12
= 240 1
imp 241 3
= 34 1
imp 243 3
= 56 1
imp 245 3
v n18
= 33 247
imp 248 3
all 249
imp 250 3
v n17
* 15 252
s 253
+ 254 13
= 255 62
imp 256 3
all 257
imp 258 3
+ 67 253
= 5 260
imp 261 3
all 262
imp 263 3
imp 264 3
imp 259 265
imp 266 3
imp 55 267
imp 251 268
all 269
all 270
s 240
+ 272 13
v n16
s 274
* 275 15
s 276
= 273 277
imp 278 3
all 279
imp 280 3
* 13 277
+ 282 240
= 22 283
imp 284 3
all 285
imp 286 3
imp 287 3
imp 281 288
imp 289 3
imp 290 3
imp 271 291
imp 292 3
imp 293 3
imp 31 294
imp 295 3
imp 296 3
all 297
imp 298 3
imp 299 3
all 300
imp 301 3
* 15 274
s 303
+ 304 13
= 305 62
imp 306 3
all 307
imp 308 3
+ 67 303
= 5 310
imp 311 3
all 312
imp 313 3
imp 314 3
imp 309 315
imp 316 3
imp 55 317
imp 251 318
all 319
all 320
s 34
+ 322 13
= 323 277
imp 324 3
all 325
imp 326 3
+ 282 34
= 22 328
imp 329 3
all 330
imp 331 3
imp 332 3
imp 327 333
imp 334 3
imp 335 3
imp 321 336
imp 337 3
imp 338 3
imp 31 339
imp 340 3
imp 341 3
all 342
imp 343 3
imp 344 3
all 345
imp 346 3
v n15
* 15 348
s 349
+ 350 13
= 351 62
imp 352 3
all 353
imp 354 3
+ 67 349
= 5 356
imp 357 3
all 358
imp 359 3
imp 360 3
imp 355 361
imp 362 3
imp 55 363
imp 251 364
all 365
all 366
s 56
+ 368 13
= 369 277
imp 370 3
all 371
imp 372 3
+ 282 56
= 22 374
imp 375 3
all 376
imp 377 3
imp 378 3
imp 373 379
imp 380 3
imp 381 3
imp 367 382
imp 383 3
imp 384 3
imp 31 385
imp 386 3
imp 387 3
all 388
imp 389 3
imp 390 3
all 391
imp 392 3
= 12 1
v n6
v n13
= 395 396
imp 394 397
+ 11 13
= 399 12
imp 400 3
all 401
imp 402 3
v n7
s 404
+ 405 13
= 406 12
imp 407 3
all 408
imp 409 3
* 12 13
+ 411 404
v n14
= 412 413
imp 414 3
all 415
imp 416 3
imp 417 3
imp 410 418
imp 419 3
imp 403 420
imp 421 3
imp 398 422
imp 423 3
+ 0 5
= 425 82
* 0 5
= 427 1
= 395 1
imp 429 6
imp 430 3
imp 428 431
imp 432 3
imp 433 3
imp 426 434
imp 435 3
+ 8 22
= 437 156
* 8 22
= 439 1
= 22 1
imp 429 441
imp 442 3
imp 440 443
imp 444 3
imp 445 3
imp 438 446
imp 447 3
+ 15 13
= 449 404
* 15 13
= 451 1
= 13 1
imp 429 453
imp 454 3
imp 452 455
imp 456 3
imp 457 3
imp 450 458
imp 459 3
+ 0 8
+ 461 13
+ 5 22
+ 463 15
= 462 464
= 240 34
= 240 56
imp 467 3
imp 466 468
imp 469 3
imp 465 470
imp 460 471
imp 448 472
imp 436 473
imp 424 474
imp 393 475
imp 347 476
imp 302 477
imp 246 478
imp 244 479
imp 242 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
imp 216 494
imp 494 216
imp 496 3
imp 495 497
imp 498 3
imp 499 3
imp 239 500
imp 501 3
all 502"
noncomputable def certificate : FermatWeakPA.Peanis.Proof :=
  fermat_weak_pa_table% "z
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
v n5
= 207 0
imp 208 80
= 118 0
imp 210 80
= 103 0
imp 212 80
s 51
+ 214 1
* 51 5
s 216
= 215 217
imp 218 80
all 219
imp 220 80
* 1 217
+ 222 51
= 17 223
imp 224 80
all 225
imp 226 80
imp 227 80
imp 221 228
imp 229 80
v n11
= 160 231
imp 232 80
all 233
imp 234 80
* 159 103
s 236
= 7 237
imp 238 80
all 239
imp 240 80
* 1 237
+ 242 5
= 118 243
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
v n10
* 5 251
s 252
+ 253 1
s 159
* 255 103
s 256
= 254 257
imp 258 80
all 259
imp 260 80
* 1 257
+ 262 252
= 118 263
imp 264 80
all 265
imp 266 80
imp 267 80
imp 261 268
imp 269 80
imp 250 270
imp 235 271
all 272
all 273
s 207
+ 275 1
v n9
s 277
* 278 5
s 279
= 276 280
imp 281 80
all 282
imp 283 80
* 1 280
+ 285 207
= 17 286
imp 287 80
all 288
imp 289 80
imp 290 80
imp 284 291
imp 292 80
imp 293 80
imp 274 294
imp 295 80
imp 296 80
imp 230 297
imp 298 80
imp 299 80
all 300
imp 301 80
imp 302 80
all 303
imp 304 80
* 5 277
s 306
+ 307 1
= 308 257
imp 309 80
all 310
imp 311 80
+ 262 306
= 118 313
imp 314 80
all 315
imp 316 80
imp 317 80
imp 312 318
imp 319 80
imp 250 320
imp 235 321
all 322
all 323
s 118
+ 325 1
= 326 280
imp 327 80
all 328
imp 329 80
+ 285 118
= 17 331
imp 332 80
all 333
imp 334 80
imp 335 80
imp 330 336
imp 337 80
imp 338 80
imp 324 339
imp 340 80
imp 341 80
imp 230 342
imp 343 80
imp 344 80
all 345
imp 346 80
imp 347 80
all 348
imp 349 80
v n8
* 5 351
s 352
+ 353 1
= 354 257
imp 355 80
all 356
imp 357 80
+ 262 352
= 118 359
imp 360 80
all 361
imp 362 80
imp 363 80
imp 358 364
imp 365 80
imp 250 366
imp 235 367
all 368
all 369
s 103
+ 371 1
= 372 280
imp 373 80
all 374
imp 375 80
+ 285 103
= 17 377
imp 378 80
all 379
imp 380 80
imp 381 80
imp 376 382
imp 383 80
imp 384 80
imp 370 385
imp 386 80
imp 387 80
imp 230 388
imp 389 80
imp 390 80
all 391
imp 392 80
imp 393 80
all 394
imp 395 80
= 18 1
imp 397 80
imp 396 398
imp 350 399
imp 305 400
imp 213 401
imp 211 402
imp 209 403
all 404
all 405
all 406
all 407
all 408
all 409
= 207 118
= 207 103
imp 412 80
imp 411 413
imp 414 80
imp 397 415
imp 396 416
imp 350 417
imp 305 418
imp 213 419
imp 211 420
imp 209 421
all 422
all 423
all 424
all 425
all 426
all 427
imp 410 428
all 429
= 7 17
imp 431 80
all 432
imp 433 80
imp 191 434
all 435
all 436
= 326 275
imp 438 80
all 439
imp 440 80
* 325 5
+ 442 103
= 443 207
* 325 1
+ 445 17
= 446 207
imp 447 195
imp 444 448
imp 441 449
all 450
all 451
all 452
all 453
all 454
all 455
= 160 371
imp 457 80
all 458
imp 459 80
* 371 1
+ 461 17
= 462 118
imp 463 80
all 464
imp 465 80
imp 466 80
imp 460 467
imp 468 80
= 7 371
imp 470 80
all 471
imp 472 80
+ 461 5
= 474 118
imp 475 80
all 476
imp 477 80
imp 478 80
imp 473 479
imp 480 80
imp 481 95
imp 469 482
all 483
all 484
all 485
all 486
* 237 1
+ 488 5
= 489 118
imp 490 80
all 491
imp 492 80
imp 493 80
imp 241 494
imp 495 80
imp 250 496
all 497
all 498
all 499
all 500
* 371 118
s 502
= 160 503
imp 504 80
all 505
imp 506 80
* 1 503
+ 508 17
= 207 509
imp 510 80
all 511
imp 512 80
imp 513 80
imp 507 514
imp 515 80
= 7 503
imp 517 80
all 518
imp 519 80
+ 508 5
= 207 521
imp 522 80
all 523
imp 524 80
imp 525 80
imp 520 526
imp 527 80
imp 528 95
imp 516 529
all 530
all 531
all 532
all 533
all 534
= 160 0
imp 536 80
all 537
imp 538 80
v n6
* 5 540
s 541
+ 542 1
= 543 257
imp 544 80
all 545
imp 546 80
+ 262 541
= 118 548
imp 549 80
all 550
imp 551 80
imp 552 80
imp 547 553
imp 554 80
imp 250 555
imp 539 556
all 557
all 558
= 372 217
imp 560 80
all 561
imp 562 80
+ 222 103
= 17 564
imp 565 80
all 566
imp 567 80
imp 568 80
imp 563 569
imp 570 80
imp 571 80
imp 559 572
imp 573 80
imp 574 80
imp 230 575
imp 576 80
imp 577 80
all 578
imp 579 80
imp 580 80
all 581
imp 582 80
= 1 51
imp 583 584
all 585
all 586
+ 51 1
= 588 6
imp 589 80
all 590
imp 591 80
all 592
= 474 17
imp 594 80
all 595
imp 596 80
imp 597 80
imp 473 598
imp 599 80
imp 600 80
all 601
imp 602 80
all 603
all 604
imp 496 250
all 606
all 607
all 608
all 609
imp 250 80
all 611
imp 612 80
all 613
all 614
all 615
s 540
= 160 617
imp 618 80
all 619
imp 620 80
v n7
* 5 622
s 623
+ 624 1
= 625 257
imp 626 80
all 627
imp 628 80
+ 262 623
= 118 630
imp 631 80
all 632
imp 633 80
imp 634 80
imp 629 635
imp 636 80
imp 250 637
imp 621 638
all 639
all 640
s 325
* 642 5
s 643
= 372 644
imp 645 80
all 646
imp 647 80
* 1 644
+ 649 103
= 17 650
imp 651 80
all 652
imp 653 80
imp 654 80
imp 648 655
imp 656 80
imp 657 80
imp 641 658
imp 659 80
imp 660 80
imp 230 661
imp 662 80
imp 663 80
all 664
imp 665 80
imp 666 80
all 667
imp 668 80
= 160 622
imp 670 80
all 671
imp 672 80
imp 673 367
all 674
all 675
* 275 5
s 677
= 372 678
imp 679 80
all 680
imp 681 80
* 1 678
+ 683 103
= 17 684
imp 685 80
all 686
imp 687 80
imp 688 80
imp 682 689
imp 690 80
imp 691 80
imp 676 692
imp 693 80
imp 694 80
imp 230 695
imp 696 80
imp 697 80
all 698
imp 699 80
imp 700 80
all 701
imp 702 80
* 1 103
= 5 704
imp 705 80
imp 703 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 669 711
all 712
all 713
all 714
= 326 678
imp 716 80
all 717
imp 718 80
+ 683 118
= 17 720
imp 721 80
all 722
imp 723 80
imp 724 80
imp 719 725
imp 726 80
imp 727 80
imp 676 728
imp 729 80
imp 730 80
imp 230 731
imp 732 80
imp 733 80
all 734
imp 735 80
imp 736 80
all 737
imp 738 80
imp 703 95
imp 739 740
all 741
all 742
all 743
all 744
= 588 17
imp 746 80
all 747
imp 748 80
= 588 5
imp 750 80
all 751
imp 752 80
= 588 66
imp 754 80
all 755
imp 756 80
imp 753 757
imp 749 758
all 759
all 760
= 160 540
imp 762 80
all 763
imp 764 80
imp 765 638
all 766
all 767
s 442
= 372 769
imp 770 80
all 771
imp 772 80
* 1 769
+ 774 103
= 17 775
imp 776 80
all 777
imp 778 80
imp 779 80
imp 773 780
imp 781 80
imp 782 80
imp 768 783
imp 784 80
imp 785 80
imp 230 786
imp 787 80
imp 788 80
all 789
imp 790 80
imp 791 80
all 792
imp 793 80
imp 794 753
all 795
all 796
imp 753 797
all 798
imp 428 410
all 800
= 66 0
= 17 1
= 5 0
imp 804 80
imp 803 805
imp 806 80
imp 807 80
= 17 0
imp 809 178
imp 810 80
imp 808 811
imp 802 812
imp 397 813
all 814
all 815
all 816
v n12
= 818 0
imp 819 80
= 231 0
imp 821 80
= 251 0
imp 823 80
v n18
= 160 825
imp 826 80
all 827
imp 828 80
v n17
* 5 830
s 831
+ 832 1
= 833 257
imp 834 80
all 835
imp 836 80
+ 262 831
= 118 838
imp 839 80
all 840
imp 841 80
imp 842 80
imp 837 843
imp 844 80
imp 250 845
imp 829 846
all 847
all 848
s 818
+ 850 1
v n16
s 852
* 853 5
s 854
= 851 855
imp 856 80
all 857
imp 858 80
* 1 855
+ 860 818
= 17 861
imp 862 80
all 863
imp 864 80
imp 865 80
imp 859 866
imp 867 80
imp 868 80
imp 849 869
imp 870 80
imp 871 80
imp 230 872
imp 873 80
imp 874 80
all 875
imp 876 80
imp 877 80
all 878
imp 879 80
* 5 852
s 881
+ 882 1
= 883 257
imp 884 80
all 885
imp 886 80
+ 262 881
= 118 888
imp 889 80
all 890
imp 891 80
imp 892 80
imp 887 893
imp 894 80
imp 250 895
imp 829 896
all 897
all 898
s 231
+ 900 1
= 901 855
imp 902 80
all 903
imp 904 80
+ 860 231
= 17 906
imp 907 80
all 908
imp 909 80
imp 910 80
imp 905 911
imp 912 80
imp 913 80
imp 899 914
imp 915 80
imp 916 80
imp 230 917
imp 918 80
imp 919 80
all 920
imp 921 80
imp 922 80
all 923
imp 924 80
v n15
* 5 926
s 927
+ 928 1
= 929 257
imp 930 80
all 931
imp 932 80
+ 262 927
= 118 934
imp 935 80
all 936
imp 937 80
imp 938 80
imp 933 939
imp 940 80
imp 250 941
imp 829 942
all 943
all 944
s 251
+ 946 1
= 947 855
imp 948 80
all 949
imp 950 80
+ 860 251
= 17 952
imp 953 80
all 954
imp 955 80
imp 956 80
imp 951 957
imp 958 80
imp 959 80
imp 945 960
imp 961 80
imp 962 80
imp 230 963
imp 964 80
imp 965 80
all 966
imp 967 80
imp 968 80
all 969
imp 970 80
= 214 0
v n13
= 540 973
imp 972 974
= 588 214
imp 976 80
all 977
imp 978 80
s 622
+ 980 1
= 981 214
imp 982 80
all 983
imp 984 80
* 214 1
+ 986 622
v n14
= 987 988
imp 989 80
all 990
imp 991 80
imp 992 80
imp 985 993
imp 994 80
imp 979 995
imp 996 80
imp 975 997
imp 998 80
+ 207 118
= 1000 277
* 207 118
= 1002 0
= 540 0
imp 1004 210
imp 1005 80
imp 1003 1006
imp 1007 80
imp 1008 80
imp 1001 1009
imp 1010 80
+ 103 17
= 1012 351
* 103 17
= 1014 0
imp 1004 809
imp 1016 80
imp 1015 1017
imp 1018 80
imp 1019 80
imp 1013 1020
imp 1021 80
= 8 622
= 56 0
imp 1004 182
imp 1025 80
imp 1024 1026
imp 1027 80
imp 1028 80
imp 1023 1029
imp 1030 80
+ 207 103
+ 1032 1
+ 124 5
= 1033 1034
imp 1035 80
imp 1031 1036
imp 1022 1037
imp 1011 1038
imp 999 1039
imp 971 1040
imp 925 1041
imp 880 1042
imp 824 1043
imp 822 1044
imp 820 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
imp 410 1059
all 1060
= 818 231
= 818 251
imp 1063 80
imp 1062 1064
imp 1065 80
imp 1035 1066
imp 1031 1067
imp 1022 1068
imp 1011 1069
imp 999 1070
imp 971 1071
imp 925 1072
imp 880 1073
imp 824 1074
imp 822 1075
imp 820 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
imp 410 1090
all 1091
imp 753 188
all 1093
= 7 103
imp 1095 80
all 1096
imp 1097 80
+ 66 1
= 1099 103
imp 1100 80
imp 1098 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
all 1107
imp 1108 80
imp 753 1109
all 1110
all 1111
= 1 103
imp 809 1113
= 588 103
imp 1115 80
all 1116
imp 1117 80
* 103 1
+ 1119 5
= 1120 118
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
imp 1098 1125
imp 1126 80
imp 1118 1127
imp 1128 80
imp 1114 1129
imp 1130 80
imp 1103 1131
all 1132
all 1133
all 1134
all 1135
= 1 17
imp 804 1137
+ 67 5
= 1139 103
imp 1140 80
all 1141
imp 1142 80
imp 1143 80
imp 434 1144
imp 1145 80
imp 749 1146
imp 1147 80
imp 1138 1148
imp 1149 80
imp 1150 80
all 1151
imp 1152 80
all 1153
all 1154
imp 1090 410
all 1156
imp 1156 80
imp 1091 1158
imp 1159 80
imp 800 80
imp 429 1161
imp 1162 80
hyp
spec 429 1 1164
mp 410 1165 1164
intro 1166
mp 429 1164 1167
spec 800 1 1164
mp 428 1169 1164
intro 1170
mp 800 1168 1171
intro 1172
mp 1163 1164 1173
spec 1091 1 1164
mp 410 1175 1164
intro 1176
mp 1091 1164 1177
spec 1156 1 1164
mp 1090 1179 1164
intro 1180
mp 1156 1178 1181
intro 1182
mp 1160 1174 1183
intro 1184
gen 1185
intro 1186
= 1 622
imp 972 1188
= 7 214
imp 1190 80
all 1191
imp 1192 80
+ 986 5
= 1194 351
imp 1195 80
all 1196
imp 1197 80
imp 1198 80
imp 1193 1199
imp 1200 80
imp 979 1201
imp 1202 80
imp 1189 1203
imp 1204 80
imp 1205 80
all 1206
= 1 351
imp 804 1208
= 1139 277
imp 1210 80
all 1211
imp 1212 80
imp 1213 80
imp 434 1214
imp 1215 80
imp 749 1216
imp 1217 80
imp 1209 1218
imp 1219 80
imp 1220 80
all 1221
imp 1222 80
spec 1154 540 1164
spec 1223 214 1224
= 540 207
= 540 118
imp 1227 80
imp 1226 1228
imp 1229 80
= 103 17
= 103 5
+ 103 103
= 1233 103
= 588 0
imp 1235 80
all 1236
imp 1237 80
spec 172 0 1164
= 119 0
imp 1240 80
all 1241
imp 1242 80
= 588 118
imp 1244 80
all 1245
imp 1246 80
= 588 207
imp 1248 80
all 1249
imp 1250 80
+ 207 1
= 1252 5
imp 1253 80
all 1254
imp 1255 80
imp 1256 753
imp 1251 1257
imp 99 753
imp 749 1259
all 1260
spec 116 51 1164
spec 1261 103 1262
spec 1258 0 1263
= 160 818
imp 1265 80
all 1266
imp 1267 80
* 5 231
s 1269
+ 1270 1
= 1271 257
imp 1272 80
all 1273
imp 1274 80
+ 262 1269
= 118 1276
imp 1277 80
all 1278
imp 1279 80
imp 1280 80
imp 1275 1281
imp 1282 80
imp 250 1283
imp 1268 1284
all 1285
all 1286
+ 617 1
* 946 5
s 1289
= 1288 1290
imp 1291 80
all 1292
imp 1293 80
* 1 1290
+ 1295 540
= 17 1296
imp 1297 80
all 1298
imp 1299 80
imp 1300 80
imp 1294 1301
imp 1302 80
imp 1303 80
imp 1287 1304
imp 1305 80
imp 1306 80
imp 230 1307
imp 1308 80
imp 1309 80
all 1310
imp 1311 80
imp 1312 80
all 1313
imp 1314 80
= 160 973
imp 1316 80
all 1317
imp 1318 80
* 5 818
s 1320
+ 1321 1
= 1322 257
imp 1323 80
all 1324
imp 1325 80
+ 262 1320
= 118 1327
imp 1328 80
all 1329
imp 1330 80
imp 1331 80
imp 1326 1332
imp 1333 80
imp 250 1334
imp 1319 1335
all 1336
all 1337
* 900 5
s 1339
= 372 1340
imp 1341 80
all 1342
imp 1343 80
* 1 1340
+ 1345 103
= 17 1346
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
imp 1344 1351
imp 1352 80
imp 1353 80
imp 1338 1354
imp 1355 80
imp 1356 80
imp 230 1357
imp 1358 80
imp 1359 80
all 1360
imp 1361 80
imp 1362 80
all 1363
imp 1364 80
imp 1365 753
* 5 973
s 1367
+ 1368 1
= 1369 257
imp 1370 80
all 1371
imp 1372 80
+ 262 1367
= 118 1374
imp 1375 80
all 1376
imp 1377 80
imp 1378 80
imp 1373 1379
imp 1380 80
imp 250 1381
imp 765 1382
all 1383
all 1384
imp 1385 783
imp 1386 80
imp 1387 80
imp 230 1388
imp 1389 80
imp 1390 80
all 1391
imp 1392 80
imp 1393 80
all 1394
imp 1395 80
imp 1396 753
all 1397
= 588 622
imp 1399 80
all 1400
imp 1401 80
spec 798 540 1164
= 0 540
imp 1404 80
= 2 622
imp 1406 80
all 1407
imp 1408 80
= 0 1
imp 1410 80
imp 1411 753
imp 88 1412
spec 201 0 1164
spec 1413 540 1414
spec 88 540 1164
mp 1409 1415 1416
refl 0
law 1418
subst 182 0 540 1164 1419
mp 1004 1164 1420
intro 1421
mp 1405 1417 1422
mp 1402 1403 1423
spec 1398 622 1424
spec 1366 103 1425
mp 1315 1426 1164
mp 1247 1264 1427
+ 118 118
+ 1429 1
+ 0 118
= 1430 1431
imp 1432 80
all 1433
imp 1434 80
+ 207 5
+ 1436 1
+ 0 5
= 1437 1438
imp 1439 80
all 1440
imp 1441 80
= 1252 0
imp 1443 80
all 1444
imp 1445 80
imp 1442 1446
+ 540 5
+ 1448 1
= 1449 18
imp 1450 80
all 1451
imp 1452 80
+ 540 1
= 1454 17
imp 1455 80
all 1456
imp 1457 80
imp 1453 1458
all 1459
spec 157 103 1164
spec 1460 0 1461
spec 1447 103 1462
+ 0 103
= 1233 1464
= 1429 1
+ 207 207
+ 1467 1
= 1468 5
imp 1469 80
all 1470
imp 1471 80
imp 1466 1472
spec 101 1233 1164
spec 1473 1464 1474
= 1 1431
spec 3 103 1164
refl 1464
law 1478
subst 1476 1464 103 1477 1479
subst 1466 103 1464 1480 1164
mp 1465 1475 1481
mp 1435 1463 1482
mp 1243 1428 1483
mp 1238 1239 1484
intro 1485
+ 118 103
= 1487 1
= 1 118
refl 103
law 1490
subst 1489 103 5 1164 1491
subst 1488 5 103 1492 1164
= 1429 119
subst 1489 103 17 1164 1491
refl 17
law 1496
subst 1113 17 103 1495 1497
refl 1233
law 1499
subst 1494 103 17 1498 1500
subst 1466 1012 103 1493 1501
mp 1234 1486 1502
intro 1503
= 326 1290
imp 1505 80
all 1506
imp 1507 80
+ 1295 118
= 17 1509
imp 1510 80
all 1511
imp 1512 80
imp 1513 80
imp 1508 1514
imp 1515 80
imp 1516 80
imp 1287 1517
imp 1518 80
imp 1519 80
imp 230 1520
imp 1521 80
imp 1522 80
all 1523
imp 1524 80
imp 1525 80
all 1526
imp 1527 80
= 981 1340
imp 1529 80
all 1530
imp 1531 80
+ 1345 622
= 17 1533
imp 1534 80
all 1535
imp 1536 80
imp 1537 80
imp 1532 1538
imp 1539 80
imp 1540 80
imp 1338 1541
imp 1542 80
imp 1543 80
imp 230 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
all 1550
imp 1551 80
= 118 1
imp 1365 1553
imp 1552 1554
= 160 988
imp 1556 80
all 1557
imp 1558 80
imp 1559 1382
all 1560
all 1561
* 850 5
s 1563
= 326 1564
imp 1565 80
all 1566
imp 1567 80
* 1 1564
+ 1569 118
= 17 1570
imp 1571 80
all 1572
imp 1573 80
imp 1574 80
imp 1568 1575
imp 1576 80
imp 1577 80
imp 1562 1578
imp 1579 80
imp 1580 80
imp 230 1581
imp 1582 80
imp 1583 80
all 1584
imp 1585 80
imp 1586 80
all 1587
imp 1588 80
= 372 1564
imp 1590 80
all 1591
imp 1592 80
+ 1569 103
= 17 1594
imp 1595 80
all 1596
imp 1597 80
imp 1598 80
imp 1593 1599
imp 1600 80
imp 1601 80
imp 1562 1602
imp 1603 80
imp 1604 80
imp 230 1605
imp 1606 80
imp 1607 80
all 1608
imp 1609 80
imp 1610 80
all 1611
imp 1612 80
imp 1613 95
imp 1589 1614
all 1615
* 5 988
s 1617
+ 1618 1
= 1619 257
imp 1620 80
all 1621
imp 1622 80
+ 262 1617
= 118 1624
imp 1625 80
all 1626
imp 1627 80
imp 1628 80
imp 1623 1629
imp 1630 80
imp 250 1631
imp 673 1632
all 1633
all 1634
imp 1635 728
imp 1636 80
imp 1637 80
imp 230 1638
imp 1639 80
imp 1640 80
all 1641
imp 1642 80
imp 1643 80
all 1644
imp 1645 80
imp 1635 692
imp 1647 80
imp 1648 80
imp 230 1649
imp 1650 80
imp 1651 80
all 1652
imp 1653 80
imp 1654 80
all 1655
imp 1656 80
imp 1657 95
imp 1646 1658
all 1659
all 1660
spec 744 540 1164
spec 1661 622 1662
spec 1616 103 1663
spec 1555 5 1664
mp 1315 1665 1164
* 5 207
s 1667
+ 1668 1
= 1669 257
imp 1670 80
all 1671
imp 1672 80
+ 262 1667
= 118 1674
imp 1675 80
all 1676
imp 1677 80
imp 1678 80
imp 1673 1679
imp 1680 80
imp 250 1681
imp 1319 1682
all 1683
all 1684
= 276 1340
imp 1686 80
all 1687
imp 1688 80
+ 1345 207
= 17 1690
imp 1691 80
all 1692
imp 1693 80
imp 1694 80
imp 1689 1695
imp 1696 80
imp 1697 80
imp 1685 1698
imp 1699 80
imp 1700 80
imp 230 1701
imp 1702 80
imp 1703 80
all 1704
imp 1705 80
imp 1706 80
all 1707
imp 1708 80
refl 540
law 1710
subst 1188 540 118 1164 1711
subst 1709 118 540 1712 1164
mp 1528 1666 1713
mp 1232 1504 1714
intro 1715
= 276 1290
imp 1717 80
all 1718
imp 1719 80
+ 1295 207
= 17 1721
imp 1722 80
all 1723
imp 1724 80
imp 1725 80
imp 1720 1726
imp 1727 80
imp 1728 80
imp 1287 1729
imp 1730 80
imp 1731 80
imp 230 1732
imp 1733 80
imp 1734 80
all 1735
imp 1736 80
imp 1737 80
all 1738
imp 1739 80
spec 1555 17 1664
mp 1315 1741 1164
= 1288 1340
imp 1743 80
all 1744
imp 1745 80
+ 1345 540
= 17 1747
imp 1748 80
all 1749
imp 1750 80
imp 1751 80
imp 1746 1752
imp 1753 80
imp 1754 80
imp 1685 1755
imp 1756 80
imp 1757 80
imp 230 1758
imp 1759 80
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
all 1764
imp 1765 80
subst 1188 540 207 1164 1711
subst 1766 207 540 1767 1164
mp 1740 1742 1768
mp 1231 1716 1769
intro 1770
mp 1227 1164 1164
intro 1772
intro 1773
mp 1229 1164 1774
intro 1775
dne 1776
mp 1227 1771 1777
intro 1778
mp 1226 1164 1164
intro 1780
intro 1781
mp 1229 1164 1782
intro 1783
dne 1784
mp 1226 1779 1785
intro 1786
mp 1230 1787 1164
intro 1788
+ 1012 0
+ 0 0
+ 1791 5
= 1790 1792
+ 5 0
= 1794 5
* 5 0
= 1796 0
= 0 0
imp 182 1798
imp 1799 80
imp 1797 1800
imp 1801 80
imp 1802 80
imp 1795 1803
imp 1804 80
+ 17 0
= 1806 17
* 17 0
= 1808 0
imp 1809 1800
imp 1810 80
imp 1811 80
imp 1807 1812
imp 1813 80
+ 103 0
= 1815 103
* 103 0
= 1817 0
imp 1818 1800
imp 1819 80
imp 1820 80
imp 1816 1821
imp 1822 80
imp 1268 321
all 1824
all 1825
imp 1826 1517
imp 1827 80
imp 1828 80
imp 230 1829
imp 1830 80
imp 1831 80
all 1832
imp 1833 80
imp 1834 80
all 1835
imp 1836 80
imp 1268 271
all 1838
all 1839
imp 1840 1729
imp 1841 80
imp 1842 80
imp 230 1843
imp 1844 80
imp 1845 80
all 1846
imp 1847 80
imp 1848 80
all 1849
imp 1850 80
imp 1004 80
= 622 0
imp 1853 80
imp 1319 1284
all 1855
all 1856
imp 1857 1755
imp 1858 80
imp 1859 80
imp 230 1860
imp 1861 80
imp 1862 80
all 1863
imp 1864 80
imp 1865 80
all 1866
imp 1867 80
imp 1319 271
all 1869
all 1870
imp 1871 1698
imp 1872 80
imp 1873 80
imp 230 1874
imp 1875 80
imp 1876 80
all 1877
imp 1878 80
imp 1879 80
all 1880
imp 1881 80
= 5 351
imp 972 1883
= 160 214
imp 1885 80
all 1886
imp 1887 80
+ 986 17
= 1889 277
imp 1890 80
all 1891
imp 1892 80
imp 1893 80
imp 1888 1894
imp 1895 80
imp 979 1896
imp 1897 80
imp 1884 1898
imp 1899 80
+ 118 0
= 1901 118
* 118 0
= 1903 0
imp 804 1798
imp 1905 80
imp 1904 1906
imp 1907 80
imp 1908 80
imp 1902 1909
imp 1910 80
imp 1818 1906
imp 1912 80
imp 1913 80
imp 1816 1914
imp 1915 80
= 25 17
= 67 0
imp 804 182
imp 1919 80
imp 1918 1920
imp 1921 80
imp 1922 80
imp 1917 1923
imp 1924 80
+ 1487 1
+ 1791 17
= 1926 1927
= 622 540
= 622 207
imp 1930 80
imp 1929 1931
imp 1932 80
imp 1928 1933
imp 1925 1934
imp 1916 1935
imp 1911 1936
imp 1900 1937
imp 1882 1938
imp 1868 1939
imp 1552 1940
imp 209 1941
imp 1852 1942
imp 1854 1943
= 351 0
imp 1945 80
s 351
+ 1947 1
= 1948 1564
imp 1949 80
all 1950
imp 1951 80
+ 1569 351
= 17 1953
imp 1954 80
all 1955
imp 1956 80
imp 1957 80
imp 1952 1958
imp 1959 80
imp 1960 80
imp 1562 1961
imp 1962 80
imp 1963 80
imp 230 1964
imp 1965 80
imp 1966 80
all 1967
imp 1968 80
imp 1969 80
all 1970
imp 1971 80
imp 1559 1335
all 1973
all 1974
= 981 1564
imp 1976 80
all 1977
imp 1978 80
+ 1569 622
= 17 1980
imp 1981 80
all 1982
imp 1983 80
imp 1984 80
imp 1979 1985
imp 1986 80
imp 1987 80
imp 1975 1988
imp 1989 80
imp 1990 80
imp 230 1991
imp 1992 80
imp 1993 80
all 1994
imp 1995 80
imp 1996 80
all 1997
imp 1998 80
imp 1559 1284
all 2000
all 2001
= 1288 1564
imp 2003 80
all 2004
imp 2005 80
+ 1569 540
= 17 2007
imp 2008 80
all 2009
imp 2010 80
imp 2011 80
imp 2006 2012
imp 2013 80
imp 2014 80
imp 2002 2015
imp 2016 80
imp 2017 80
imp 230 2018
imp 2019 80
imp 2020 80
all 2021
imp 2022 80
imp 2023 80
all 2024
imp 2025 80
= 17 277
imp 972 2027
= 372 214
imp 2029 80
all 2030
imp 2031 80
+ 986 103
= 2033 251
imp 2034 80
all 2035
imp 2036 80
imp 2037 80
imp 2032 2038
imp 2039 80
imp 979 2040
imp 2041 80
imp 2028 2042
imp 2043 80
+ 207 0
= 2045 207
* 207 0
= 2047 0
imp 809 1798
imp 2049 80
imp 2048 2050
imp 2051 80
imp 2052 80
imp 2046 2053
imp 2054 80
imp 1904 2050
imp 2056 80
imp 2057 80
imp 1902 2058
imp 2059 80
= 8 103
imp 809 182
imp 2062 80
imp 1024 2063
imp 2064 80
imp 2065 80
imp 2061 2066
imp 2067 80
+ 1000 1
= 2069 1792
= 351 622
= 351 540
imp 2072 80
imp 2071 2073
imp 2074 80
imp 2070 2075
imp 2068 2076
imp 2060 2077
imp 2055 2078
imp 2044 2079
imp 2026 2080
imp 1999 2081
imp 1972 2082
imp 1852 2083
imp 1854 2084
imp 1946 2085
all 2086
= 277 0
imp 2088 80
= 160 926
imp 2090 80
all 2091
imp 2092 80
imp 2093 1632
all 2094
all 2095
+ 278 1
s 973
* 2098 5
s 2099
= 2097 2100
imp 2101 80
all 2102
imp 2103 80
* 1 2100
+ 2105 277
= 17 2106
imp 2107 80
all 2108
imp 2109 80
imp 2110 80
imp 2104 2111
imp 2112 80
imp 2113 80
imp 2096 2114
imp 2115 80
imp 2116 80
imp 230 2117
imp 2118 80
imp 2119 80
all 2120
imp 2121 80
imp 2122 80
all 2123
imp 2124 80
imp 2093 1382
all 2126
all 2127
= 1948 2100
imp 2129 80
all 2130
imp 2131 80
+ 2105 351
= 17 2133
imp 2134 80
all 2135
imp 2136 80
imp 2137 80
imp 2132 2138
imp 2139 80
imp 2140 80
imp 2128 2141
imp 2142 80
imp 2143 80
imp 230 2144
imp 2145 80
imp 2146 80
all 2147
imp 2148 80
imp 2149 80
all 2150
imp 2151 80
imp 2093 1335
all 2153
all 2154
= 981 2100
imp 2156 80
all 2157
imp 2158 80
+ 2105 622
= 17 2160
imp 2161 80
all 2162
imp 2163 80
imp 2164 80
imp 2159 2165
imp 2166 80
imp 2167 80
imp 2155 2168
imp 2169 80
imp 2170 80
imp 230 2171
imp 2172 80
imp 2173 80
all 2174
imp 2175 80
imp 2176 80
all 2177
imp 2178 80
= 103 251
imp 972 2180
= 326 214
imp 2182 80
all 2183
imp 2184 80
+ 986 118
= 2186 231
imp 2187 80
all 2188
imp 2189 80
imp 2190 80
imp 2185 2191
imp 2192 80
imp 979 2193
imp 2194 80
imp 2181 2195
imp 2196 80
+ 540 0
= 2198 540
* 540 0
= 2200 0
imp 212 1798
imp 2202 80
imp 2201 2203
imp 2204 80
imp 2205 80
imp 2199 2206
imp 2207 80
+ 207 17
= 2209 207
* 207 17
= 2211 0
imp 212 809
imp 2213 80
imp 2212 2214
imp 2215 80
imp 2216 80
imp 2210 2217
imp 2218 80
= 8 118
imp 212 182
imp 2221 80
imp 1024 2222
imp 2223 80
imp 2224 80
imp 2220 2225
imp 2226 80
+ 540 207
+ 2228 1
+ 0 17
+ 2230 5
= 2229 2231
= 277 351
= 277 622
imp 2234 80
imp 2233 2235
imp 2236 80
imp 2232 2237
imp 2227 2238
imp 2219 2239
imp 2208 2240
imp 2197 2241
imp 2179 2242
imp 2152 2243
imp 2125 2244
imp 1854 2245
imp 1946 2246
imp 2089 2247
all 2248
all 2249
= 160 852
imp 2251 80
all 2252
imp 2253 80
imp 2254 942
all 2255
all 2256
s 988
* 2258 5
s 2259
= 947 2260
imp 2261 80
all 2262
imp 2263 80
* 1 2260
+ 2265 251
= 17 2266
imp 2267 80
all 2268
imp 2269 80
imp 2270 80
imp 2264 2271
imp 2272 80
imp 2273 80
imp 2257 2274
imp 2275 80
imp 2276 80
imp 230 2277
imp 2278 80
imp 2279 80
all 2280
imp 2281 80
imp 2282 80
all 2283
imp 2284 80
imp 2254 1632
all 2286
all 2287
= 2097 2260
imp 2289 80
all 2290
imp 2291 80
+ 2265 277
= 17 2293
imp 2294 80
all 2295
imp 2296 80
imp 2297 80
imp 2292 2298
imp 2299 80
imp 2300 80
imp 2288 2301
imp 2302 80
imp 2303 80
imp 230 2304
imp 2305 80
imp 2306 80
all 2307
imp 2308 80
imp 2309 80
all 2310
imp 2311 80
imp 2254 1382
all 2313
all 2314
= 1948 2260
imp 2316 80
all 2317
imp 2318 80
+ 2265 351
= 17 2320
imp 2321 80
all 2322
imp 2323 80
imp 2324 80
imp 2319 2325
imp 2326 80
imp 2327 80
imp 2315 2328
imp 2329 80
imp 2330 80
imp 230 2331
imp 2332 80
imp 2333 80
all 2334
imp 2335 80
imp 2336 80
all 2337
imp 2338 80
= 118 231
imp 972 2340
= 276 214
imp 2342 80
all 2343
imp 2344 80
+ 986 207
= 2346 818
imp 2347 80
all 2348
imp 2349 80
imp 2350 80
imp 2345 2351
imp 2352 80
imp 979 2353
imp 2354 80
imp 2341 2355
imp 2356 80
+ 622 0
= 2358 622
* 622 0
= 2360 0
imp 210 1798
imp 2362 80
imp 2361 2363
imp 2364 80
imp 2365 80
imp 2359 2366
imp 2367 80
= 1012 540
imp 210 809
imp 2370 80
imp 1015 2371
imp 2372 80
imp 2373 80
imp 2369 2374
imp 2375 80
= 8 207
imp 210 182
imp 2378 80
imp 1024 2379
imp 2380 80
imp 2381 80
imp 2377 2382
imp 2383 80
+ 622 103
+ 2385 1
= 2386 2231
= 251 277
= 251 351
imp 2389 80
imp 2388 2390
imp 2391 80
imp 2387 2392
imp 2384 2393
imp 2376 2394
imp 2368 2395
imp 2357 2396
imp 2339 2397
imp 2312 2398
imp 2285 2399
imp 1946 2400
imp 2089 2401
imp 824 2402
all 2403
all 2404
all 2405
= 160 830
imp 2407 80
all 2408
imp 2409 80
imp 2410 896
all 2411
all 2412
s 926
* 2414 5
s 2415
= 901 2416
imp 2417 80
all 2418
imp 2419 80
* 1 2416
+ 2421 231
= 17 2422
imp 2423 80
all 2424
imp 2425 80
imp 2426 80
imp 2420 2427
imp 2428 80
imp 2429 80
imp 2413 2430
imp 2431 80
imp 2432 80
imp 230 2433
imp 2434 80
imp 2435 80
all 2436
imp 2437 80
imp 2438 80
all 2439
imp 2440 80
imp 2410 942
all 2442
all 2443
= 947 2416
imp 2445 80
all 2446
imp 2447 80
+ 2421 251
= 17 2449
imp 2450 80
all 2451
imp 2452 80
imp 2453 80
imp 2448 2454
imp 2455 80
imp 2456 80
imp 2444 2457
imp 2458 80
imp 2459 80
imp 230 2460
imp 2461 80
imp 2462 80
all 2463
imp 2464 80
imp 2465 80
all 2466
imp 2467 80
imp 2410 1632
all 2469
all 2470
= 2097 2416
imp 2472 80
all 2473
imp 2474 80
+ 2421 277
= 17 2476
imp 2477 80
all 2478
imp 2479 80
imp 2480 80
imp 2475 2481
imp 2482 80
imp 2483 80
imp 2471 2484
imp 2485 80
imp 2486 80
imp 230 2487
imp 2488 80
imp 2489 80
all 2490
imp 2491 80
imp 2492 80
all 2493
imp 2494 80
= 207 818
imp 972 2496
= 1288 214
imp 2498 80
all 2499
imp 2500 80
+ 986 540
= 2502 973
imp 2503 80
all 2504
imp 2505 80
imp 2506 80
imp 2501 2507
imp 2508 80
imp 979 2509
imp 2510 80
imp 2497 2511
imp 2512 80
+ 351 118
= 2514 351
* 351 118
= 2516 0
imp 208 210
imp 2518 80
imp 2517 2519
imp 2520 80
imp 2521 80
imp 2515 2522
imp 2523 80
= 1012 622
imp 208 809
imp 2526 80
imp 1015 2527
imp 2528 80
imp 2529 80
imp 2525 2530
imp 2531 80
= 8 540
imp 208 182
imp 2534 80
imp 1024 2535
imp 2536 80
imp 2537 80
imp 2533 2538
imp 2539 80
+ 351 103
+ 2541 1
= 2542 1034
= 231 251
= 231 277
imp 2545 80
imp 2544 2546
imp 2547 80
imp 2543 2548
imp 2540 2549
imp 2532 2550
imp 2524 2551
imp 2513 2552
imp 2495 2553
imp 2468 2554
imp 2441 2555
imp 2089 2556
imp 824 2557
imp 822 2558
all 2559
all 2560
all 2561
all 2562
= 973 0
imp 2564 80
v n19
= 160 2566
imp 2567 80
all 2568
imp 2569 80
* 5 825
s 2571
+ 2572 1
= 2573 257
imp 2574 80
all 2575
imp 2576 80
+ 262 2571
= 118 2578
imp 2579 80
all 2580
imp 2581 80
imp 2582 80
imp 2577 2583
imp 2584 80
imp 250 2585
imp 2570 2586
all 2587
all 2588
+ 2098 1
s 830
* 2591 5
s 2592
= 2590 2593
imp 2594 80
all 2595
imp 2596 80
* 1 2593
+ 2598 973
= 17 2599
imp 2600 80
all 2601
imp 2602 80
imp 2603 80
imp 2597 2604
imp 2605 80
imp 2606 80
imp 2589 2607
imp 2608 80
imp 2609 80
imp 230 2610
imp 2611 80
imp 2612 80
all 2613
imp 2614 80
imp 2615 80
all 2616
imp 2617 80
imp 2570 846
all 2619
all 2620
= 851 2593
imp 2622 80
all 2623
imp 2624 80
+ 2598 818
= 17 2626
imp 2627 80
all 2628
imp 2629 80
imp 2630 80
imp 2625 2631
imp 2632 80
imp 2633 80
imp 2621 2634
imp 2635 80
imp 2636 80
imp 230 2637
imp 2638 80
imp 2639 80
all 2640
imp 2641 80
imp 2642 80
all 2643
imp 2644 80
imp 2570 896
all 2646
all 2647
= 901 2593
imp 2649 80
all 2650
imp 2651 80
+ 2598 231
= 17 2653
imp 2654 80
all 2655
imp 2656 80
imp 2657 80
imp 2652 2658
imp 2659 80
imp 2660 80
imp 2648 2661
imp 2662 80
imp 2663 80
imp 230 2664
imp 2665 80
imp 2666 80
all 2667
imp 2668 80
imp 2669 80
all 2670
imp 2671 80
= 540 988
imp 972 2673
= 987 926
imp 2675 80
all 2676
imp 2677 80
imp 2678 80
imp 985 2679
imp 2680 80
imp 979 2681
imp 2682 80
imp 2674 2683
imp 2684 80
= 1000 251
imp 2686 1009
imp 2687 80
= 1012 277
imp 2689 1020
imp 2690 80
= 8 351
imp 2692 1029
imp 2693 80
= 973 818
= 973 231
imp 2696 80
imp 2695 2697
imp 2698 80
imp 1035 2699
imp 2694 2700
imp 2691 2701
imp 2688 2702
imp 2685 2703
imp 2672 2704
imp 2645 2705
imp 2618 2706
imp 822 2707
imp 820 2708
imp 2565 2709
all 2710
all 2711
all 2712
all 2713
all 2714
all 2715
= 988 0
imp 2717 80
v n20
= 160 2719
imp 2720 80
all 2721
imp 2722 80
* 5 2566
s 2724
+ 2725 1
= 2726 257
imp 2727 80
all 2728
imp 2729 80
+ 262 2724
= 118 2731
imp 2732 80
all 2733
imp 2734 80
imp 2735 80
imp 2730 2736
imp 2737 80
imp 250 2738
imp 2723 2739
all 2740
all 2741
+ 2258 1
s 825
* 2744 5
s 2745
= 2743 2746
imp 2747 80
all 2748
imp 2749 80
* 1 2746
+ 2751 988
= 17 2752
imp 2753 80
all 2754
imp 2755 80
imp 2756 80
imp 2750 2757
imp 2758 80
imp 2759 80
imp 2742 2760
imp 2761 80
imp 2762 80
imp 230 2763
imp 2764 80
imp 2765 80
all 2766
imp 2767 80
imp 2768 80
all 2769
imp 2770 80
imp 2723 2586
all 2772
all 2773
= 2590 2746
imp 2775 80
all 2776
imp 2777 80
+ 2751 973
= 17 2779
imp 2780 80
all 2781
imp 2782 80
imp 2783 80
imp 2778 2784
imp 2785 80
imp 2786 80
imp 2774 2787
imp 2788 80
imp 2789 80
imp 230 2790
imp 2791 80
imp 2792 80
all 2793
imp 2794 80
imp 2795 80
all 2796
imp 2797 80
imp 2723 846
all 2799
all 2800
= 947 2746
imp 2802 80
all 2803
imp 2804 80
+ 2751 251
= 17 2806
imp 2807 80
all 2808
imp 2809 80
imp 2810 80
imp 2805 2811
imp 2812 80
imp 2813 80
imp 2801 2814
imp 2815 80
imp 2816 80
imp 230 2817
imp 2818 80
imp 2819 80
all 2820
imp 2821 80
imp 2822 80
all 2823
imp 2824 80
= 540 926
imp 972 2826
= 987 852
imp 2828 80
all 2829
imp 2830 80
imp 2831 80
imp 985 2832
imp 2833 80
imp 979 2834
imp 2835 80
imp 2827 2836
imp 2837 80
= 1000 231
imp 2839 1009
imp 2840 80
= 1012 251
imp 2842 1020
imp 2843 80
= 988 973
= 988 818
imp 2846 80
imp 2845 2847
imp 2848 80
imp 1035 2849
imp 1031 2850
imp 2844 2851
imp 2841 2852
imp 2838 2853
imp 2825 2854
imp 2798 2855
imp 2771 2856
imp 820 2857
imp 2565 2858
imp 2718 2859
all 2860
all 2861
all 2862
all 2863
all 2864
all 2865
all 2866
= 926 0
imp 2868 80
v n21
= 160 2870
imp 2871 80
all 2872
imp 2873 80
* 5 2719
s 2875
+ 2876 1
= 2877 257
imp 2878 80
all 2879
imp 2880 80
+ 262 2875
= 118 2882
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
imp 2881 2887
imp 2888 80
imp 250 2889
imp 2874 2890
all 2891
all 2892
+ 2414 1
s 2566
* 2895 5
s 2896
= 2894 2897
imp 2898 80
all 2899
imp 2900 80
* 1 2897
+ 2902 926
= 17 2903
imp 2904 80
all 2905
imp 2906 80
imp 2907 80
imp 2901 2908
imp 2909 80
imp 2910 80
imp 2893 2911
imp 2912 80
imp 2913 80
imp 230 2914
imp 2915 80
imp 2916 80
all 2917
imp 2918 80
imp 2919 80
all 2920
imp 2921 80
imp 2874 2739
all 2923
all 2924
= 901 2897
imp 2926 80
all 2927
imp 2928 80
+ 2902 231
= 17 2930
imp 2931 80
all 2932
imp 2933 80
imp 2934 80
imp 2929 2935
imp 2936 80
imp 2937 80
imp 2925 2938
imp 2939 80
imp 2940 80
imp 230 2941
imp 2942 80
imp 2943 80
all 2944
imp 2945 80
imp 2946 80
all 2947
imp 2948 80
imp 2874 2586
all 2950
all 2951
= 947 2897
imp 2953 80
all 2954
imp 2955 80
+ 2902 251
= 17 2957
imp 2958 80
all 2959
imp 2960 80
imp 2961 80
imp 2956 2962
imp 2963 80
imp 2964 80
imp 2952 2965
imp 2966 80
imp 2967 80
imp 230 2968
imp 2969 80
imp 2970 80
all 2971
imp 2972 80
imp 2973 80
all 2974
imp 2975 80
= 540 852
imp 972 2977
= 987 830
imp 2979 80
all 2980
imp 2981 80
imp 2982 80
imp 985 2983
imp 2984 80
imp 979 2985
imp 2986 80
imp 2978 2987
imp 2988 80
= 1000 818
imp 2990 1009
imp 2991 80
= 926 988
= 926 973
imp 2994 80
imp 2993 2995
imp 2996 80
imp 1035 2997
imp 1031 2998
imp 1022 2999
imp 2992 3000
imp 2989 3001
imp 2976 3002
imp 2949 3003
imp 2922 3004
imp 2565 3005
imp 2718 3006
imp 2869 3007
all 3008
all 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
= 852 0
imp 3017 80
v n22
= 160 3019
imp 3020 80
all 3021
imp 3022 80
* 5 2870
s 3024
+ 3025 1
= 3026 257
imp 3027 80
all 3028
imp 3029 80
+ 262 3024
= 118 3031
imp 3032 80
all 3033
imp 3034 80
imp 3035 80
imp 3030 3036
imp 3037 80
imp 250 3038
imp 3023 3039
all 3040
all 3041
s 2719
* 3043 5
s 3044
= 851 3045
imp 3046 80
all 3047
imp 3048 80
* 1 3045
+ 3050 818
= 17 3051
imp 3052 80
all 3053
imp 3054 80
imp 3055 80
imp 3049 3056
imp 3057 80
imp 3058 80
imp 3042 3059
imp 3060 80
imp 3061 80
imp 230 3062
imp 3063 80
imp 3064 80
all 3065
imp 3066 80
imp 3067 80
all 3068
imp 3069 80
imp 3023 2890
all 3071
all 3072
= 901 3045
imp 3074 80
all 3075
imp 3076 80
+ 3050 231
= 17 3078
imp 3079 80
all 3080
imp 3081 80
imp 3082 80
imp 3077 3083
imp 3084 80
imp 3085 80
imp 3073 3086
imp 3087 80
imp 3088 80
imp 230 3089
imp 3090 80
imp 3091 80
all 3092
imp 3093 80
imp 3094 80
all 3095
imp 3096 80
imp 3023 2739
all 3098
all 3099
= 947 3045
imp 3101 80
all 3102
imp 3103 80
+ 3050 251
= 17 3105
imp 3106 80
all 3107
imp 3108 80
imp 3109 80
imp 3104 3110
imp 3111 80
imp 3112 80
imp 3100 3113
imp 3114 80
imp 3115 80
imp 230 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
imp 3121 80
all 3122
imp 3123 80
= 540 830
imp 972 3125
= 987 825
imp 3127 80
all 3128
imp 3129 80
imp 3130 80
imp 985 3131
imp 3132 80
imp 979 3133
imp 3134 80
imp 3126 3135
imp 3136 80
= 852 926
= 852 988
imp 3139 80
imp 3138 3140
imp 3141 80
imp 1035 3142
imp 1031 3143
imp 1022 3144
imp 1011 3145
imp 3137 3146
imp 3124 3147
imp 3097 3148
imp 3070 3149
imp 2718 3150
imp 2869 3151
imp 3018 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
all 3160
all 3161
= 830 0
imp 3163 80
v n23
= 160 3165
imp 3166 80
all 3167
imp 3168 80
* 5 3019
s 3170
+ 3171 1
= 3172 257
imp 3173 80
all 3174
imp 3175 80
+ 262 3170
= 118 3177
imp 3178 80
all 3179
imp 3180 80
imp 3181 80
imp 3176 3182
imp 3183 80
imp 250 3184
imp 3169 3185
all 3186
all 3187
s 2870
* 3189 5
s 3190
= 851 3191
imp 3192 80
all 3193
imp 3194 80
* 1 3191
+ 3196 818
= 17 3197
imp 3198 80
all 3199
imp 3200 80
imp 3201 80
imp 3195 3202
imp 3203 80
imp 3204 80
imp 3188 3205
imp 3206 80
imp 3207 80
imp 230 3208
imp 3209 80
imp 3210 80
all 3211
imp 3212 80
imp 3213 80
all 3214
imp 3215 80
imp 3169 3039
all 3217
all 3218
= 901 3191
imp 3220 80
all 3221
imp 3222 80
+ 3196 231
= 17 3224
imp 3225 80
all 3226
imp 3227 80
imp 3228 80
imp 3223 3229
imp 3230 80
imp 3231 80
imp 3219 3232
imp 3233 80
imp 3234 80
imp 230 3235
imp 3236 80
imp 3237 80
all 3238
imp 3239 80
imp 3240 80
all 3241
imp 3242 80
imp 3169 942
all 3244
all 3245
= 947 3191
imp 3247 80
all 3248
imp 3249 80
+ 3196 251
= 17 3251
imp 3252 80
all 3253
imp 3254 80
imp 3255 80
imp 3250 3256
imp 3257 80
imp 3258 80
imp 3246 3259
imp 3260 80
imp 3261 80
imp 230 3262
imp 3263 80
imp 3264 80
all 3265
imp 3266 80
imp 3267 80
all 3268
imp 3269 80
= 540 825
imp 972 3271
= 987 2566
imp 3273 80
all 3274
imp 3275 80
imp 3276 80
imp 985 3277
imp 3278 80
imp 979 3279
imp 3280 80
imp 3272 3281
imp 3282 80
= 830 852
= 830 251
imp 3285 80
imp 3284 3286
imp 3287 80
imp 1035 3288
imp 1031 3289
imp 1022 3290
imp 1011 3291
imp 3283 3292
imp 3270 3293
imp 3243 3294
imp 3216 3295
imp 824 3296
imp 3018 3297
imp 3164 3298
all 3299
all 3300
all 3301
all 3302
all 3303
all 3304
all 3305
all 3306
all 3307
all 3308
= 825 0
imp 3310 80
v n24
= 160 3312
imp 3313 80
all 3314
imp 3315 80
* 5 3165
s 3317
+ 3318 1
= 3319 257
imp 3320 80
all 3321
imp 3322 80
+ 262 3317
= 118 3324
imp 3325 80
all 3326
imp 3327 80
imp 3328 80
imp 3323 3329
imp 3330 80
imp 250 3331
imp 3316 3332
all 3333
all 3334
s 3019
* 3336 5
s 3337
= 851 3338
imp 3339 80
all 3340
imp 3341 80
* 1 3338
+ 3343 818
= 17 3344
imp 3345 80
all 3346
imp 3347 80
imp 3348 80
imp 3342 3349
imp 3350 80
imp 3351 80
imp 3335 3352
imp 3353 80
imp 3354 80
imp 230 3355
imp 3356 80
imp 3357 80
all 3358
imp 3359 80
imp 3360 80
all 3361
imp 3362 80
imp 3316 896
all 3364
all 3365
= 901 3338
imp 3367 80
all 3368
imp 3369 80
+ 3343 231
= 17 3371
imp 3372 80
all 3373
imp 3374 80
imp 3375 80
imp 3370 3376
imp 3377 80
imp 3378 80
imp 3366 3379
imp 3380 80
imp 3381 80
imp 230 3382
imp 3383 80
imp 3384 80
all 3385
imp 3386 80
imp 3387 80
all 3388
imp 3389 80
imp 3316 942
all 3391
all 3392
= 947 3338
imp 3394 80
all 3395
imp 3396 80
+ 3343 251
= 17 3398
imp 3399 80
all 3400
imp 3401 80
imp 3402 80
imp 3397 3403
imp 3404 80
imp 3405 80
imp 3393 3406
imp 3407 80
imp 3408 80
imp 230 3409
imp 3410 80
imp 3411 80
all 3412
imp 3413 80
imp 3414 80
all 3415
imp 3416 80
= 540 2566
imp 972 3418
= 987 2719
imp 3420 80
all 3421
imp 3422 80
imp 3423 80
imp 985 3424
imp 3425 80
imp 979 3426
imp 3427 80
imp 3419 3428
imp 3429 80
= 825 231
= 825 251
imp 3432 80
imp 3431 3433
imp 3434 80
imp 1035 3435
imp 1031 3436
imp 1022 3437
imp 1011 3438
imp 3430 3439
imp 3417 3440
imp 3390 3441
imp 3363 3442
imp 824 3443
imp 822 3444
imp 3311 3445
all 3446
all 3447
all 3448
all 3449
all 3450
all 3451
all 3452
all 3453
all 3454
all 3455
all 3456
v n25
= 160 3458
imp 3459 80
all 3460
imp 3461 80
imp 3462 846
all 3463
all 3464
s 3165
* 3466 5
s 3467
= 851 3468
imp 3469 80
all 3470
imp 3471 80
* 1 3468
+ 3473 818
= 17 3474
imp 3475 80
all 3476
imp 3477 80
imp 3478 80
imp 3472 3479
imp 3480 80
imp 3481 80
imp 3465 3482
imp 3483 80
imp 3484 80
imp 230 3485
imp 3486 80
imp 3487 80
all 3488
imp 3489 80
imp 3490 80
all 3491
imp 3492 80
imp 3462 896
all 3494
all 3495
= 901 3468
imp 3497 80
all 3498
imp 3499 80
+ 3473 231
= 17 3501
imp 3502 80
all 3503
imp 3504 80
imp 3505 80
imp 3500 3506
imp 3507 80
imp 3508 80
imp 3496 3509
imp 3510 80
imp 3511 80
imp 230 3512
imp 3513 80
imp 3514 80
all 3515
imp 3516 80
imp 3517 80
all 3518
imp 3519 80
imp 3462 942
all 3521
all 3522
= 947 3468
imp 3524 80
all 3525
imp 3526 80
+ 3473 251
= 17 3528
imp 3529 80
all 3530
imp 3531 80
imp 3532 80
imp 3527 3533
imp 3534 80
imp 3535 80
imp 3523 3536
imp 3537 80
imp 3538 80
imp 230 3539
imp 3540 80
imp 3541 80
all 3542
imp 3543 80
imp 3544 80
all 3545
imp 3546 80
= 540 2719
imp 972 3548
= 987 2870
imp 3550 80
all 3551
imp 3552 80
imp 3553 80
imp 985 3554
imp 3555 80
imp 979 3556
imp 3557 80
imp 3549 3558
imp 3559 80
imp 3560 1070
imp 3547 3561
imp 3520 3562
imp 3493 3563
imp 824 3564
imp 822 3565
imp 820 3566
all 3567
all 3568
all 3569
all 3570
all 3571
all 3572
all 3573
all 3574
all 3575
all 3576
all 3577
all 3578
spec 3579 540 1164
spec 3457 207 3580
spec 3309 118 3581
spec 3162 103 3582
spec 3016 17 3583
spec 2867 5 3584
spec 2716 1 3585
spec 1082 103 3586
spec 2563 0 3587
spec 2406 17 3588
spec 2250 0 3589
spec 2087 5 3590
spec 1944 0 3591
mp 1852 3592 1164
mp 209 3593 1164
mp 211 3594 1164
mp 1315 3595 1164
mp 1851 3596 1164
mp 1837 3597 1164
mp 1205 3598 1164
add0 103
law 3600
mp 1816 1164 3601
mul0 103
law 3603
mp 1818 1164 3604
intro 1419
mp 1799 3605 3606
intro 3607
mp 1820 3602 3608
intro 3609
mp 1823 3599 3610
add0 17
law 3612
mp 1807 1164 3613
mul0 17
law 3615
mp 1809 1164 3616
mp 1799 3617 3606
intro 3618
mp 1811 3614 3619
intro 3620
mp 1814 3611 3621
add0 5
law 3623
mp 1795 1164 3624
mul0 5
law 3626
mp 1797 1164 3627
mp 1799 3628 3606
intro 3629
mp 1802 3625 3630
intro 3631
mp 1805 3622 3632
+ 1487 0
= 3634 1
= 1 1927
= 1927 1
spec 3 5 1164
= 1927 42
add0 0
law 3640
refl 1792
law 3642
subst 3639 1791 0 3641 3643
subst 3637 1438 5 3638 3644
subst 3636 1792 5 3645 3643
subst 1488 5 1792 3646 1164
+ 17 103
= 1 1487
+ 1 118
= 119 3650
spec 15 103 1164
spec 3651 17 3652
refl 1012
law 3654
subst 3649 1012 3648 3653 3655
+ 3648 0
add0 3648
law 3658
+ 1 0
= 3634 3660
refl 1790
law 3662
subst 3661 1012 3648 3653 3663
subst 3635 3657 3648 3659 3664
subst 3635 3648 1012 3656 3665
subst 3635 1012 1792 3647 3666
mp 1793 3633 3667
mp 1230 1789 3668
mp 80 1164 3669
intro 3670
gen 3671
mp 1207 1225 3672
intro 3673
dne 3674
intro 3675
intro 3676
intro 3677
intro 3678
intro 3679
intro 3680
intro 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
intro 3688
gen 3689
mp 1157 1187 3690
intro 3691
= 1099 118
imp 3693 80
imp 1098 3694
imp 3695 80
imp 3696 80
all 3697
imp 3698 80
imp 3699 80
all 3700
imp 3701 80
imp 753 3702
spec 1111 5 1164
spec 3703 1 3704
spec 1413 1 1414
spec 88 1 1164
mp 88 3706 3707
subst 182 0 1 1164 1419
mp 182 1164 3709
intro 3710
mp 1411 3708 3711
mp 753 3705 3712
imp 1131 80
all 3714
imp 3715 80
imp 212 1489
= 7 118
imp 3718 80
all 3719
imp 3720 80
* 118 1
+ 3722 5
= 3723 207
imp 3724 80
all 3725
imp 3726 80
imp 3727 80
imp 3721 3728
imp 3729 80
imp 1247 3730
imp 3731 80
imp 3717 3732
imp 3733 80
imp 3734 80
all 3735
imp 3736 80
spec 3735 1 1164
+ 1014 1
= 3739 118
imp 3740 80
imp 3721 3741
imp 3742 80
imp 3743 3734
= 7 207
imp 3745 80
all 3746
imp 3747 80
* 118 5
+ 3749 1
= 3750 207
imp 3751 80
imp 3748 3752
imp 3753 80
= 1 207
imp 210 3755
* 207 1
+ 3757 5
= 3758 540
imp 3759 80
all 3760
imp 3761 80
imp 3762 80
imp 3748 3763
imp 3764 80
imp 1251 3765
imp 3766 80
imp 3756 3767
imp 3768 80
imp 3754 3769
all 3770
= 1099 540
imp 3772 80
imp 1098 3773
imp 3774 80
= 1 540
imp 809 3776
= 1120 622
imp 3778 80
all 3779
imp 3780 80
imp 3781 80
imp 1098 3782
imp 3783 80
imp 1118 3784
imp 3785 80
imp 3777 3786
imp 3787 80
imp 3775 3788
all 3789
all 3790
spec 1135 103 1164
spec 3791 17 3792
spec 3771 5 3793
spec 3744 1 3794
mp 1103 3795 1164
mp 1131 3738 3796
intro 3797
mp 3737 1164 3798
intro 3799
gen 3800
mp 1105 1164 3801
intro 3802
dne 3803
mp 3716 1164 3804
intro 3805
gen 3806
mp 1108 3713 3807
intro 3808
dne 3809
mp 1153 1164 3810
intro 3811
= 5 5
imp 182 3813
+ 56 17
= 3815 17
imp 3816 80
all 3817
imp 3818 80
imp 3819 80
imp 177 3820
imp 3821 80
imp 753 3822
imp 3823 80
imp 3814 3824
imp 3825 80
spec 1151 5 1164
refl 5
law 3828
intro 3829
mp 3814 1164 3830
imp 753 1411
spec 180 0 1164
spec 3832 1 3833
mp 753 3834 1164
= 1 5
refl 1
law 3837
subst 3836 1 0 1164 3838
mp 1410 3835 3839
intro 3840
dne 3841
intro 3842
mp 3823 3831 3843
intro 3844
mp 3826 3827 3845
intro 3846
mp 1153 1164 3847
intro 3848
mp 183 3812 3849
intro 3850
dne 3851
gen 3852
gen 3853
mp 1155 3692 3854
intro 3855
= 0 17
spec 3832 17 3833
= 588 159
imp 3859 80
all 3860
imp 3861 80
imp 177 753
imp 3862 3863
spec 1261 184 1262
spec 3864 17 3865
imp 88 592
spec 166 0 1164
spec 3867 1 3868
mp 88 3869 3707
mp 592 3866 3870
mp 1098 1164 1164
intro 3872
intro 3873
mp 1102 1164 3874
intro 3875
dne 3876
mp 1098 3871 3877
mp 1118 3858 3878
subst 1113 17 0 1164 1497
mp 3857 3879 3880
intro 3881
dne 3882
intro 3883
mp 1114 1164 3884
mp 1098 1164 3877
spec 1122 5 1164
mp 1100 1164 1164
intro 3888
intro 3889
mp 1102 1164 3890
intro 3891
dne 3892
mp 1100 3887 3893
intro 3894
mp 1124 3886 3895
intro 3896
intro 3897
mp 1128 3885 3898
intro 3899
intro 3900
gen 3901
gen 3902
gen 3903
gen 3904
mp 1136 3856 3905
intro 3906
spec 1093 1 1164
mp 753 3908 1164
+ 139 1
= 3910 118
imp 3911 80
imp 3721 3912
imp 3913 80
imp 3914 80
all 3915
imp 3916 80
imp 3917 80
all 3918
imp 3919 80
= 1099 207
imp 3921 80
imp 1098 3922
imp 3923 80
imp 3924 80
all 3925
imp 3926 80
imp 3927 80
all 3928
imp 3929 80
subst 1137 5 184 1164 3829
= 7 159
imp 3932 80
all 3933
imp 3934 80
* 159 1
+ 3936 5
= 3937 118
imp 3938 80
all 3939
imp 3940 80
imp 3941 80
imp 3935 3942
imp 3943 80
imp 3944 80
all 3945
spec 604 1 1164
spec 603 17 3947
= 7 325
imp 3949 80
all 3950
imp 3951 80
* 371 5
+ 3953 1
= 3954 207
imp 3955 80
imp 3952 3956
imp 3957 80
imp 3958 80
all 3959
imp 3960 80
imp 3961 80
all 3962
imp 3963 80
= 7 275
imp 3965 80
all 3966
imp 3967 80
+ 442 1
= 3969 540
imp 3970 80
imp 3968 3971
imp 3972 80
imp 3973 80
all 3974
imp 3975 80
imp 3976 80
all 3977
imp 3978 80
spec 3977 1 1164
imp 460 3939
imp 3981 80
spec 3959 5 1164
mp 460 1164 1164
mp 3938 3984 1164
intro 3985
mp 3982 3983 3986
intro 3987
mp 3961 3980 3988
intro 3989
mp 3979 1164 3990
intro 3991
gen 3992
mp 3940 1164 3993
intro 3994
dne 3995
intro 3996
mp 3941 1164 1164
intro 3998
intro 3999
mp 3943 1164 4000
intro 4001
dne 4002
mp 3941 3997 4003
intro 4004
mp 3935 1164 1164
intro 4006
intro 4007
mp 3943 1164 4008
intro 4009
dne 4010
mp 3935 4005 4011
intro 4012
mp 3944 4013 1164
mp 3964 1164 4014
intro 4015
gen 4016
mp 3946 3948 4017
intro 4018
dne 4019
subst 3930 184 5 3931 4020
mp 3920 1164 4021
intro 4022
gen 4023
mp 187 3909 4024
intro 4025
dne 4026
intro 4027
gen 4028
gen 4029
mp 1112 3907 4030
intro 4031
spec 189 1 1164
mp 183 4033 3841
intro 4034
gen 4035
mp 1094 4032 4036
intro 4037
= 622 988
imp 972 4039
= 1948 214
imp 4041 80
all 4042
imp 4043 80
+ 986 351
= 4045 926
imp 4046 80
all 4047
imp 4048 80
imp 4049 80
imp 4044 4050
imp 4051 80
imp 979 4052
imp 4053 80
imp 4040 4054
imp 4055 80
= 2228 251
* 540 207
= 4058 0
imp 1853 208
imp 4060 80
imp 4059 4061
imp 4062 80
imp 4063 80
imp 4057 4064
imp 4065 80
= 1487 277
* 118 103
= 4068 0
imp 1853 212
imp 4070 80
imp 4069 4071
imp 4072 80
imp 4073 80
imp 4067 4074
imp 4075 80
= 25 351
imp 1853 182
imp 4078 80
imp 1918 4079
imp 4080 80
imp 4081 80
imp 4077 4082
imp 4083 80
+ 540 118
+ 4085 1
+ 1032 17
= 4086 4087
imp 4088 80
imp 4084 4089
imp 4076 4090
imp 4066 4091
imp 4056 4092
imp 2672 4093
imp 2645 4094
imp 2618 4095
imp 822 4096
imp 820 4097
imp 2565 4098
= 851 2746
imp 4100 80
all 4101
imp 4102 80
+ 2751 818
= 17 4104
imp 4105 80
all 4106
imp 4107 80
imp 4108 80
imp 4103 4109
imp 4110 80
imp 4111 80
imp 2801 4112
imp 4113 80
imp 4114 80
imp 230 4115
imp 4116 80
imp 4117 80
all 4118
imp 4119 80
imp 4120 80
all 4121
imp 4122 80
= 351 926
imp 972 4124
= 2097 214
imp 4126 80
all 4127
imp 4128 80
+ 986 277
= 4130 852
imp 4131 80
all 4132
imp 4133 80
imp 4134 80
imp 4129 4135
imp 4136 80
imp 979 4137
imp 4138 80
imp 4125 4139
imp 4140 80
+ 622 540
= 4142 231
* 622 540
= 4144 0
imp 1945 1004
imp 4146 80
imp 4145 4147
imp 4148 80
imp 4149 80
imp 4143 4150
imp 4151 80
imp 1945 210
imp 4153 80
imp 1003 4154
imp 4155 80
imp 4156 80
imp 2686 4157
imp 4158 80
= 8 277
imp 1945 182
imp 4161 80
imp 1024 4162
imp 4163 80
imp 4164 80
imp 4160 4165
imp 4166 80
+ 622 207
+ 4168 1
+ 4085 5
= 4169 4170
imp 4171 80
imp 4167 4172
imp 4159 4173
imp 4152 4174
imp 4141 4175
imp 4123 4176
imp 2798 4177
imp 2771 4178
imp 820 4179
imp 2565 4180
imp 2718 4181
all 4182
= 2743 2897
imp 4184 80
all 4185
imp 4186 80
+ 2902 988
= 17 4188
imp 4189 80
all 4190
imp 4191 80
imp 4192 80
imp 4187 4193
imp 4194 80
imp 4195 80
imp 2925 4196
imp 4197 80
imp 4198 80
imp 230 4199
imp 4200 80
imp 4201 80
all 4202
imp 4203 80
imp 4204 80
all 4205
imp 4206 80
= 2590 2897
imp 4208 80
all 4209
imp 4210 80
+ 2902 973
= 17 4212
imp 4213 80
all 4214
imp 4215 80
imp 4216 80
imp 4211 4217
imp 4218 80
imp 4219 80
imp 2952 4220
imp 4221 80
imp 4222 80
imp 230 4223
imp 4224 80
imp 4225 80
all 4226
imp 4227 80
imp 4228 80
all 4229
imp 4230 80
= 277 852
imp 972 4232
= 947 214
imp 4234 80
all 4235
imp 4236 80
+ 986 251
= 4238 830
imp 4239 80
all 4240
imp 4241 80
imp 4242 80
imp 4237 4243
imp 4244 80
imp 979 4245
imp 4246 80
imp 4233 4247
imp 4248 80
+ 351 622
= 4250 818
* 351 622
= 4252 0
imp 2088 1853
imp 4254 80
imp 4253 4255
imp 4256 80
imp 4257 80
imp 4251 4258
imp 4259 80
+ 540 17
= 4261 231
* 540 17
= 4263 0
imp 2088 809
imp 4265 80
imp 4264 4266
imp 4267 80
imp 4268 80
imp 4262 4269
imp 4270 80
= 8 251
imp 2088 182
imp 4273 80
imp 1024 4274
imp 4275 80
imp 4276 80
imp 4272 4277
imp 4278 80
+ 351 540
+ 4280 1
+ 622 17
+ 4282 5
= 4281 4283
imp 4284 80
imp 4279 4285
imp 4271 4286
imp 4260 4287
imp 4249 4288
imp 4231 4289
imp 4207 4290
imp 2922 4291
imp 2565 4292
imp 2718 4293
imp 2869 4294
all 4295
all 4296
+ 853 1
= 4298 3045
imp 4299 80
all 4300
imp 4301 80
+ 3050 852
= 17 4303
imp 4304 80
all 4305
imp 4306 80
imp 4307 80
imp 4302 4308
imp 4309 80
imp 4310 80
imp 3042 4311
imp 4312 80
imp 4313 80
imp 230 4314
imp 4315 80
imp 4316 80
all 4317
imp 4318 80
imp 4319 80
all 4320
imp 4321 80
= 2894 3045
imp 4323 80
all 4324
imp 4325 80
+ 3050 926
= 17 4327
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
imp 4326 4332
imp 4333 80
imp 4334 80
imp 3073 4335
imp 4336 80
imp 4337 80
imp 230 4338
imp 4339 80
imp 4340 80
all 4341
imp 4342 80
imp 4343 80
all 4344
imp 4345 80
= 2743 3045
imp 4347 80
all 4348
imp 4349 80
+ 3050 988
= 17 4351
imp 4352 80
all 4353
imp 4354 80
imp 4355 80
imp 4350 4356
imp 4357 80
imp 4358 80
imp 3100 4359
imp 4360 80
imp 4361 80
imp 230 4362
imp 4363 80
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
all 4368
imp 4369 80
= 251 830
imp 972 4371
= 901 214
imp 4373 80
all 4374
imp 4375 80
+ 986 231
= 4377 825
imp 4378 80
all 4379
imp 4380 80
imp 4381 80
imp 4376 4382
imp 4383 80
imp 979 4384
imp 4385 80
imp 4372 4386
imp 4387 80
+ 277 351
= 4389 973
* 277 351
= 4391 0
imp 823 1945
imp 4393 80
imp 4392 4394
imp 4395 80
imp 4396 80
imp 4390 4397
imp 4398 80
= 1012 818
imp 823 809
imp 4401 80
imp 1015 4402
imp 4403 80
imp 4404 80
imp 4400 4405
imp 4406 80
= 8 231
imp 823 182
imp 4409 80
imp 1024 4410
imp 4411 80
imp 4412 80
imp 4408 4413
imp 4414 80
+ 277 103
+ 4416 1
+ 351 17
+ 4418 5
= 4417 4419
imp 4420 80
imp 4415 4421
imp 4407 4422
imp 4399 4423
imp 4388 4424
imp 4370 4425
imp 4346 4426
imp 4322 4427
imp 2718 4428
imp 2869 4429
imp 3018 4430
all 4431
all 4432
all 4433
+ 2591 1
= 4435 3191
imp 4436 80
all 4437
imp 4438 80
+ 3196 830
= 17 4440
imp 4441 80
all 4442
imp 4443 80
imp 4444 80
imp 4439 4445
imp 4446 80
imp 4447 80
imp 3188 4448
imp 4449 80
imp 4450 80
imp 230 4451
imp 4452 80
imp 4453 80
all 4454
imp 4455 80
imp 4456 80
all 4457
imp 4458 80
= 4298 3191
imp 4460 80
all 4461
imp 4462 80
+ 3196 852
= 17 4464
imp 4465 80
all 4466
imp 4467 80
imp 4468 80
imp 4463 4469
imp 4470 80
imp 4471 80
imp 3219 4472
imp 4473 80
imp 4474 80
imp 230 4475
imp 4476 80
imp 4477 80
all 4478
imp 4479 80
imp 4480 80
all 4481
imp 4482 80
imp 3169 2890
all 4484
all 4485
= 2894 3191
imp 4487 80
all 4488
imp 4489 80
+ 3196 926
= 17 4491
imp 4492 80
all 4493
imp 4494 80
imp 4495 80
imp 4490 4496
imp 4497 80
imp 4498 80
imp 4486 4499
imp 4500 80
imp 4501 80
imp 230 4502
imp 4503 80
imp 4504 80
all 4505
imp 4506 80
imp 4507 80
all 4508
imp 4509 80
= 231 825
imp 972 4511
= 851 214
imp 4513 80
all 4514
imp 4515 80
+ 986 818
= 4517 2566
imp 4518 80
all 4519
imp 4520 80
imp 4521 80
imp 4516 4522
imp 4523 80
imp 979 4524
imp 4525 80
imp 4512 4526
imp 4527 80
+ 251 118
= 4529 988
* 251 118
= 4531 0
imp 821 210
imp 4533 80
imp 4532 4534
imp 4535 80
imp 4536 80
imp 4530 4537
imp 4538 80
= 1012 973
imp 821 809
imp 4541 80
imp 1015 4542
imp 4543 80
imp 4544 80
imp 4540 4545
imp 4546 80
= 8 818
imp 821 182
imp 4549 80
imp 1024 4550
imp 4551 80
imp 4552 80
imp 4548 4553
imp 4554 80
+ 251 103
+ 4556 1
= 4557 1034
imp 4558 80
imp 4555 4559
imp 4547 4560
imp 4539 4561
imp 4528 4562
imp 4510 4563
imp 4483 4564
imp 4459 4565
imp 2869 4566
imp 3018 4567
imp 3164 4568
all 4569
all 4570
all 4571
all 4572
+ 2744 1
= 4574 3338
imp 4575 80
all 4576
imp 4577 80
+ 3343 825
= 17 4579
imp 4580 80
all 4581
imp 4582 80
imp 4583 80
imp 4578 4584
imp 4585 80
imp 4586 80
imp 3335 4587
imp 4588 80
imp 4589 80
imp 230 4590
imp 4591 80
imp 4592 80
all 4593
imp 4594 80
imp 4595 80
all 4596
imp 4597 80
imp 3316 3185
all 4599
all 4600
= 4435 3338
imp 4602 80
all 4603
imp 4604 80
+ 3343 830
= 17 4606
imp 4607 80
all 4608
imp 4609 80
imp 4610 80
imp 4605 4611
imp 4612 80
imp 4613 80
imp 4601 4614
imp 4615 80
imp 4616 80
imp 230 4617
imp 4618 80
imp 4619 80
all 4620
imp 4621 80
imp 4622 80
all 4623
imp 4624 80
imp 3316 3039
all 4626
all 4627
= 4298 3338
imp 4629 80
all 4630
imp 4631 80
+ 3343 852
= 17 4633
imp 4634 80
all 4635
imp 4636 80
imp 4637 80
imp 4632 4638
imp 4639 80
imp 4640 80
imp 4628 4641
imp 4642 80
imp 4643 80
imp 230 4644
imp 4645 80
imp 4646 80
all 4647
imp 4648 80
imp 4649 80
all 4650
imp 4651 80
= 818 2566
imp 972 4653
= 2590 214
imp 4655 80
all 4656
imp 4657 80
+ 986 973
= 4659 2719
imp 4660 80
all 4661
imp 4662 80
imp 4663 80
imp 4658 4664
imp 4665 80
imp 979 4666
imp 4667 80
imp 4654 4668
imp 4669 80
= 1000 926
imp 819 210
imp 4672 80
imp 1003 4673
imp 4674 80
imp 4675 80
imp 4671 4676
imp 4677 80
= 1012 988
imp 819 809
imp 4680 80
imp 1015 4681
imp 4682 80
imp 4683 80
imp 4679 4684
imp 4685 80
= 8 973
imp 819 182
imp 4688 80
imp 1024 4689
imp 4690 80
imp 4691 80
imp 4687 4692
imp 4693 80
imp 4694 1036
imp 4686 4695
imp 4678 4696
imp 4670 4697
imp 4652 4698
imp 4625 4699
imp 4598 4700
imp 3018 4701
imp 3164 4702
imp 3311 4703
all 4704
all 4705
all 4706
all 4707
all 4708
= 2566 0
imp 4710 80
* 5 3312
s 4712
+ 4713 1
= 4714 257
imp 4715 80
all 4716
imp 4717 80
+ 262 4712
= 118 4719
imp 4720 80
all 4721
imp 4722 80
imp 4723 80
imp 4718 4724
imp 4725 80
imp 250 4726
imp 3462 4727
all 4728
all 4729
+ 2895 1
= 4731 3468
imp 4732 80
all 4733
imp 4734 80
+ 3473 2566
= 17 4736
imp 4737 80
all 4738
imp 4739 80
imp 4740 80
imp 4735 4741
imp 4742 80
imp 4743 80
imp 4730 4744
imp 4745 80
imp 4746 80
imp 230 4747
imp 4748 80
imp 4749 80
all 4750
imp 4751 80
imp 4752 80
all 4753
imp 4754 80
imp 3462 3332
all 4756
all 4757
= 4574 3468
imp 4759 80
all 4760
imp 4761 80
+ 3473 825
= 17 4763
imp 4764 80
all 4765
imp 4766 80
imp 4767 80
imp 4762 4768
imp 4769 80
imp 4770 80
imp 4758 4771
imp 4772 80
imp 4773 80
imp 230 4774
imp 4775 80
imp 4776 80
all 4777
imp 4778 80
imp 4779 80
all 4780
imp 4781 80
imp 3462 3185
all 4783
all 4784
= 4435 3468
imp 4786 80
all 4787
imp 4788 80
+ 3473 830
= 17 4790
imp 4791 80
all 4792
imp 4793 80
imp 4794 80
imp 4789 4795
imp 4796 80
imp 4797 80
imp 4785 4798
imp 4799 80
imp 4800 80
imp 230 4801
imp 4802 80
imp 4803 80
all 4804
imp 4805 80
imp 4806 80
all 4807
imp 4808 80
= 1000 852
imp 4810 1009
imp 4811 80
= 1012 926
imp 4813 1020
imp 4814 80
= 8 988
imp 4816 1029
imp 4817 80
imp 4818 1036
imp 4815 4819
imp 4812 4820
imp 3560 4821
imp 4809 4822
imp 4782 4823
imp 4755 4824
imp 3164 4825
imp 3311 4826
imp 4711 4827
all 4828
all 4829
all 4830
all 4831
all 4832
all 4833
= 2719 0
imp 4835 80
v n26
= 160 4837
imp 4838 80
all 4839
imp 4840 80
* 5 3458
s 4842
+ 4843 1
= 4844 257
imp 4845 80
all 4846
imp 4847 80
+ 262 4842
= 118 4849
imp 4850 80
all 4851
imp 4852 80
imp 4853 80
imp 4848 4854
imp 4855 80
imp 250 4856
imp 4841 4857
all 4858
all 4859
+ 3043 1
s 3312
* 4862 5
s 4863
= 4861 4864
imp 4865 80
all 4866
imp 4867 80
* 1 4864
+ 4869 2719
= 17 4870
imp 4871 80
all 4872
imp 4873 80
imp 4874 80
imp 4868 4875
imp 4876 80
imp 4877 80
imp 4860 4878
imp 4879 80
imp 4880 80
imp 230 4881
imp 4882 80
imp 4883 80
all 4884
imp 4885 80
imp 4886 80
all 4887
imp 4888 80
imp 4841 4727
all 4890
all 4891
= 4731 4864
imp 4893 80
all 4894
imp 4895 80
+ 4869 2566
= 17 4897
imp 4898 80
all 4899
imp 4900 80
imp 4901 80
imp 4896 4902
imp 4903 80
imp 4904 80
imp 4892 4905
imp 4906 80
imp 4907 80
imp 230 4908
imp 4909 80
imp 4910 80
all 4911
imp 4912 80
imp 4913 80
all 4914
imp 4915 80
imp 4841 3332
all 4917
all 4918
= 947 4864
imp 4920 80
all 4921
imp 4922 80
+ 4869 251
= 17 4924
imp 4925 80
all 4926
imp 4927 80
imp 4928 80
imp 4923 4929
imp 4930 80
imp 4931 80
imp 4919 4932
imp 4933 80
imp 4934 80
imp 230 4935
imp 4936 80
imp 4937 80
all 4938
imp 4939 80
imp 4940 80
all 4941
imp 4942 80
= 540 2870
imp 972 4944
= 987 3019
imp 4946 80
all 4947
imp 4948 80
imp 4949 80
imp 985 4950
imp 4951 80
imp 979 4952
imp 4953 80
imp 4945 4954
imp 4955 80
= 1000 830
imp 4957 1009
imp 4958 80
= 1012 852
imp 4960 1020
imp 4961 80
imp 4962 1037
imp 4959 4963
imp 4956 4964
imp 4943 4965
imp 4916 4966
imp 4889 4967
imp 3311 4968
imp 4711 4969
imp 4836 4970
all 4971
all 4972
all 4973
all 4974
all 4975
all 4976
all 4977
= 2870 0
imp 4979 80
v n27
= 160 4981
imp 4982 80
all 4983
imp 4984 80
* 5 4837
s 4986
+ 4987 1
= 4988 257
imp 4989 80
all 4990
imp 4991 80
+ 262 4986
= 118 4993
imp 4994 80
all 4995
imp 4996 80
imp 4997 80
imp 4992 4998
imp 4999 80
imp 250 5000
imp 4985 5001
all 5002
all 5003
+ 3189 1
s 3458
* 5006 5
s 5007
= 5005 5008
imp 5009 80
all 5010
imp 5011 80
* 1 5008
+ 5013 2870
= 17 5014
imp 5015 80
all 5016
imp 5017 80
imp 5018 80
imp 5012 5019
imp 5020 80
imp 5021 80
imp 5004 5022
imp 5023 80
imp 5024 80
imp 230 5025
imp 5026 80
imp 5027 80
all 5028
imp 5029 80
imp 5030 80
all 5031
imp 5032 80
imp 4985 4857
all 5034
all 5035
= 901 5008
imp 5037 80
all 5038
imp 5039 80
+ 5013 231
= 17 5041
imp 5042 80
all 5043
imp 5044 80
imp 5045 80
imp 5040 5046
imp 5047 80
imp 5048 80
imp 5036 5049
imp 5050 80
imp 5051 80
imp 230 5052
imp 5053 80
imp 5054 80
all 5055
imp 5056 80
imp 5057 80
all 5058
imp 5059 80
imp 4985 4727
all 5061
all 5062
= 947 5008
imp 5064 80
all 5065
imp 5066 80
+ 5013 251
= 17 5068
imp 5069 80
all 5070
imp 5071 80
imp 5072 80
imp 5067 5073
imp 5074 80
imp 5075 80
imp 5063 5076
imp 5077 80
imp 5078 80
imp 230 5079
imp 5080 80
imp 5081 80
all 5082
imp 5083 80
imp 5084 80
all 5085
imp 5086 80
= 540 3019
imp 972 5088
= 987 3165
imp 5090 80
all 5091
imp 5092 80
imp 5093 80
imp 985 5094
imp 5095 80
imp 979 5096
imp 5097 80
imp 5089 5098
imp 5099 80
= 1000 825
imp 5101 1009
imp 5102 80
imp 5103 1038
imp 5100 5104
imp 5087 5105
imp 5060 5106
imp 5033 5107
imp 4711 5108
imp 4836 5109
imp 4980 5110
all 5111
all 5112
all 5113
all 5114
all 5115
all 5116
all 5117
all 5118
= 3019 0
imp 5120 80
v n28
= 160 5122
imp 5123 80
all 5124
imp 5125 80
* 5 4981
s 5127
+ 5128 1
= 5129 257
imp 5130 80
all 5131
imp 5132 80
+ 262 5127
= 118 5134
imp 5135 80
all 5136
imp 5137 80
imp 5138 80
imp 5133 5139
imp 5140 80
imp 250 5141
imp 5126 5142
all 5143
all 5144
s 4837
* 5146 5
s 5147
= 851 5148
imp 5149 80
all 5150
imp 5151 80
* 1 5148
+ 5153 818
= 17 5154
imp 5155 80
all 5156
imp 5157 80
imp 5158 80
imp 5152 5159
imp 5160 80
imp 5161 80
imp 5145 5162
imp 5163 80
imp 5164 80
imp 230 5165
imp 5166 80
imp 5167 80
all 5168
imp 5169 80
imp 5170 80
all 5171
imp 5172 80
imp 5126 5001
all 5174
all 5175
= 901 5148
imp 5177 80
all 5178
imp 5179 80
+ 5153 231
= 17 5181
imp 5182 80
all 5183
imp 5184 80
imp 5185 80
imp 5180 5186
imp 5187 80
imp 5188 80
imp 5176 5189
imp 5190 80
imp 5191 80
imp 230 5192
imp 5193 80
imp 5194 80
all 5195
imp 5196 80
imp 5197 80
all 5198
imp 5199 80
imp 5126 4857
all 5201
all 5202
= 947 5148
imp 5204 80
all 5205
imp 5206 80
+ 5153 251
= 17 5208
imp 5209 80
all 5210
imp 5211 80
imp 5212 80
imp 5207 5213
imp 5214 80
imp 5215 80
imp 5203 5216
imp 5217 80
imp 5218 80
imp 230 5219
imp 5220 80
imp 5221 80
all 5222
imp 5223 80
imp 5224 80
all 5225
imp 5226 80
= 540 3165
imp 972 5228
= 987 3312
imp 5230 80
all 5231
imp 5232 80
imp 5233 80
imp 985 5234
imp 5235 80
imp 979 5236
imp 5237 80
imp 5229 5238
imp 5239 80
imp 5240 1039
imp 5227 5241
imp 5200 5242
imp 5173 5243
imp 4836 5244
imp 4980 5245
imp 5121 5246
all 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
all 5254
all 5255
= 3165 0
imp 5257 80
v n29
= 160 5259
imp 5260 80
all 5261
imp 5262 80
* 5 5122
s 5264
+ 5265 1
= 5266 257
imp 5267 80
all 5268
imp 5269 80
+ 262 5264
= 118 5271
imp 5272 80
all 5273
imp 5274 80
imp 5275 80
imp 5270 5276
imp 5277 80
imp 250 5278
imp 5263 5279
all 5280
all 5281
s 4981
* 5283 5
s 5284
= 851 5285
imp 5286 80
all 5287
imp 5288 80
* 1 5285
+ 5290 818
= 17 5291
imp 5292 80
all 5293
imp 5294 80
imp 5295 80
imp 5289 5296
imp 5297 80
imp 5298 80
imp 5282 5299
imp 5300 80
imp 5301 80
imp 230 5302
imp 5303 80
imp 5304 80
all 5305
imp 5306 80
imp 5307 80
all 5308
imp 5309 80
imp 5263 5142
all 5311
all 5312
= 901 5285
imp 5314 80
all 5315
imp 5316 80
+ 5290 231
= 17 5318
imp 5319 80
all 5320
imp 5321 80
imp 5322 80
imp 5317 5323
imp 5324 80
imp 5325 80
imp 5313 5326
imp 5327 80
imp 5328 80
imp 230 5329
imp 5330 80
imp 5331 80
all 5332
imp 5333 80
imp 5334 80
all 5335
imp 5336 80
imp 5263 942
all 5338
all 5339
= 947 5285
imp 5341 80
all 5342
imp 5343 80
+ 5290 251
= 17 5345
imp 5346 80
all 5347
imp 5348 80
imp 5349 80
imp 5344 5350
imp 5351 80
imp 5352 80
imp 5340 5353
imp 5354 80
imp 5355 80
imp 230 5356
imp 5357 80
imp 5358 80
all 5359
imp 5360 80
imp 5361 80
all 5362
imp 5363 80
= 540 3312
imp 972 5365
= 987 3458
imp 5367 80
all 5368
imp 5369 80
imp 5370 80
imp 985 5371
imp 5372 80
imp 979 5373
imp 5374 80
imp 5366 5375
imp 5376 80
imp 5377 1039
imp 5364 5378
imp 5337 5379
imp 5310 5380
imp 824 5381
imp 5121 5382
imp 5258 5383
all 5384
all 5385
all 5386
all 5387
all 5388
all 5389
all 5390
all 5391
all 5392
all 5393
= 3312 0
imp 5395 80
v n30
= 160 5397
imp 5398 80
all 5399
imp 5400 80
* 5 5259
s 5402
+ 5403 1
= 5404 257
imp 5405 80
all 5406
imp 5407 80
+ 262 5402
= 118 5409
imp 5410 80
all 5411
imp 5412 80
imp 5413 80
imp 5408 5414
imp 5415 80
imp 250 5416
imp 5401 5417
all 5418
all 5419
s 5122
* 5421 5
s 5422
= 851 5423
imp 5424 80
all 5425
imp 5426 80
* 1 5423
+ 5428 818
= 17 5429
imp 5430 80
all 5431
imp 5432 80
imp 5433 80
imp 5427 5434
imp 5435 80
imp 5436 80
imp 5420 5437
imp 5438 80
imp 5439 80
imp 230 5440
imp 5441 80
imp 5442 80
all 5443
imp 5444 80
imp 5445 80
all 5446
imp 5447 80
imp 5401 896
all 5449
all 5450
= 901 5423
imp 5452 80
all 5453
imp 5454 80
+ 5428 231
= 17 5456
imp 5457 80
all 5458
imp 5459 80
imp 5460 80
imp 5455 5461
imp 5462 80
imp 5463 80
imp 5451 5464
imp 5465 80
imp 5466 80
imp 230 5467
imp 5468 80
imp 5469 80
all 5470
imp 5471 80
imp 5472 80
all 5473
imp 5474 80
imp 5401 942
all 5476
all 5477
= 947 5423
imp 5479 80
all 5480
imp 5481 80
+ 5428 251
= 17 5483
imp 5484 80
all 5485
imp 5486 80
imp 5487 80
imp 5482 5488
imp 5489 80
imp 5490 80
imp 5478 5491
imp 5492 80
imp 5493 80
imp 230 5494
imp 5495 80
imp 5496 80
all 5497
imp 5498 80
imp 5499 80
all 5500
imp 5501 80
= 540 3458
imp 972 5503
= 987 4837
imp 5505 80
all 5506
imp 5507 80
imp 5508 80
imp 985 5509
imp 5510 80
imp 979 5511
imp 5512 80
imp 5504 5513
imp 5514 80
imp 5515 1039
imp 5502 5516
imp 5475 5517
imp 5448 5518
imp 824 5519
imp 822 5520
imp 5396 5521
all 5522
all 5523
all 5524
all 5525
all 5526
all 5527
all 5528
all 5529
all 5530
all 5531
all 5532
v n31
= 160 5534
imp 5535 80
all 5536
imp 5537 80
imp 5538 846
all 5539
all 5540
s 5259
* 5542 5
s 5543
= 851 5544
imp 5545 80
all 5546
imp 5547 80
* 1 5544
+ 5549 818
= 17 5550
imp 5551 80
all 5552
imp 5553 80
imp 5554 80
imp 5548 5555
imp 5556 80
imp 5557 80
imp 5541 5558
imp 5559 80
imp 5560 80
imp 230 5561
imp 5562 80
imp 5563 80
all 5564
imp 5565 80
imp 5566 80
all 5567
imp 5568 80
imp 5538 896
all 5570
all 5571
= 901 5544
imp 5573 80
all 5574
imp 5575 80
+ 5549 231
= 17 5577
imp 5578 80
all 5579
imp 5580 80
imp 5581 80
imp 5576 5582
imp 5583 80
imp 5584 80
imp 5572 5585
imp 5586 80
imp 5587 80
imp 230 5588
imp 5589 80
imp 5590 80
all 5591
imp 5592 80
imp 5593 80
all 5594
imp 5595 80
imp 5538 942
all 5597
all 5598
= 947 5544
imp 5600 80
all 5601
imp 5602 80
+ 5549 251
= 17 5604
imp 5605 80
all 5606
imp 5607 80
imp 5608 80
imp 5603 5609
imp 5610 80
imp 5611 80
imp 5599 5612
imp 5613 80
imp 5614 80
imp 230 5615
imp 5616 80
imp 5617 80
all 5618
imp 5619 80
imp 5620 80
all 5621
imp 5622 80
= 540 4837
imp 972 5624
= 987 4981
imp 5626 80
all 5627
imp 5628 80
imp 5629 80
imp 985 5630
imp 5631 80
imp 979 5632
imp 5633 80
imp 5625 5634
imp 5635 80
imp 5636 1039
imp 5623 5637
imp 5596 5638
imp 5569 5639
imp 824 5640
imp 822 5641
imp 820 5642
all 5643
all 5644
all 5645
all 5646
all 5647
all 5648
all 5649
all 5650
all 5651
all 5652
all 5653
all 5654
imp 3316 271
all 5656
all 5657
= 276 3338
imp 5659 80
all 5660
imp 5661 80
+ 3343 207
= 17 5663
imp 5664 80
all 5665
imp 5666 80
imp 5667 80
imp 5662 5668
imp 5669 80
imp 5670 80
imp 5658 5671
imp 5672 80
imp 5673 80
imp 230 5674
imp 5675 80
imp 5676 80
all 5677
imp 5678 80
imp 5679 80
all 5680
imp 5681 80
imp 3316 321
all 5683
all 5684
= 326 3338
imp 5686 80
all 5687
imp 5688 80
+ 3343 118
= 17 5690
imp 5691 80
all 5692
imp 5693 80
imp 5694 80
imp 5689 5695
imp 5696 80
imp 5697 80
imp 5685 5698
imp 5699 80
imp 5700 80
imp 230 5701
imp 5702 80
imp 5703 80
all 5704
imp 5705 80
imp 5706 80
all 5707
imp 5708 80
imp 3316 367
all 5710
all 5711
= 372 3338
imp 5713 80
all 5714
imp 5715 80
+ 3343 103
= 17 5717
imp 5718 80
all 5719
imp 5720 80
imp 5721 80
imp 5716 5722
imp 5723 80
imp 5724 80
imp 5712 5725
imp 5726 80
imp 5727 80
imp 230 5728
imp 5729 80
imp 5730 80
all 5731
imp 5732 80
imp 5733 80
all 5734
imp 5735 80
imp 5736 398
imp 5709 5737
imp 5682 5738
imp 213 5739
imp 211 5740
imp 209 5741
all 5742
all 5743
all 5744
all 5745
all 5746
all 5747
spec 1060 973 1164
mp 5748 5749 1164
spec 5655 818 5750
spec 5533 231 5751
spec 5394 251 5752
spec 5256 277 5753
spec 5119 351 5754
spec 4978 622 5755
spec 4834 540 5756
spec 4709 207 5757
spec 4573 118 5758
spec 4434 103 5759
spec 4297 17 5760
spec 4183 5 5761
spec 4099 1 5762
mp 820 5763 1164
mp 822 5764 1164
mp 824 5765 1164
mp 880 5766 1164
mp 925 5767 1164
mp 971 5768 1164
mp 999 5769 1164
mp 1011 5770 1164
mp 1022 5771 1164
mp 1031 5772 1164
mp 1035 5773 1164
intro 5774
dne 5775
intro 5776
intro 5777
intro 5778
intro 5779
intro 5780
intro 5781
intro 5782
intro 5783
intro 5784
intro 5785
intro 5786
gen 5787
gen 5788
gen 5789
gen 5790
gen 5791
gen 5792
gen 5793
gen 5794
gen 5795
gen 5796
gen 5797
gen 5798
gen 5799
intro 5800
gen 5801
mp 1092 4038 5802
intro 5803
= 207 277
imp 5805 211
imp 5806 80
imp 5807 80
= 118 277
imp 5809 80
imp 208 5810
imp 5811 80
imp 5808 5812
= 103 351
imp 809 80
imp 5814 5815
imp 5816 80
imp 5817 80
= 17 351
imp 5819 80
imp 212 5820
imp 5821 80
imp 5818 5822
= 5 622
imp 5824 183
imp 5825 80
imp 5826 80
imp 1188 80
imp 804 5828
imp 5829 80
imp 5827 5830
= 4389 622
= 372 2593
imp 5833 80
all 5834
imp 5835 80
+ 2598 103
= 17 5837
imp 5838 80
all 5839
imp 5840 80
imp 5841 80
imp 5836 5842
imp 5843 80
imp 5844 80
imp 2648 5845
imp 5846 80
imp 5847 80
imp 230 5848
imp 5849 80
imp 5850 80
all 5851
imp 5852 80
imp 5853 80
all 5854
imp 5855 80
+ 251 277
= 5857 1
imp 5858 80
imp 5856 5859
imp 2645 5860
imp 2618 5861
imp 822 5862
imp 820 5863
imp 2565 5864
= 326 2746
imp 5866 80
all 5867
imp 5868 80
+ 2751 118
= 17 5870
imp 5871 80
all 5872
imp 5873 80
imp 5874 80
imp 5869 5875
imp 5876 80
imp 5877 80
imp 2774 5878
imp 5879 80
imp 5880 80
imp 230 5881
imp 5882 80
imp 5883 80
all 5884
imp 5885 80
imp 5886 80
all 5887
imp 5888 80
= 372 2746
imp 5890 80
all 5891
imp 5892 80
+ 2751 103
= 17 5894
imp 5895 80
all 5896
imp 5897 80
imp 5898 80
imp 5893 5899
imp 5900 80
imp 5901 80
imp 2801 5902
imp 5903 80
imp 5904 80
imp 230 5905
imp 5906 80
imp 5907 80
all 5908
imp 5909 80
imp 5910 80
all 5911
imp 5912 80
+ 231 5
= 5914 1
imp 5915 80
imp 5913 5916
imp 5889 5917
imp 2771 5918
imp 820 5919
imp 2565 5920
imp 2718 5921
all 5922
= 276 2897
imp 5924 80
all 5925
imp 5926 80
+ 2902 207
= 17 5928
imp 5929 80
all 5930
imp 5931 80
imp 5932 80
imp 5927 5933
imp 5934 80
imp 5935 80
imp 2893 5936
imp 5937 80
imp 5938 80
imp 230 5939
imp 5940 80
imp 5941 80
all 5942
imp 5943 80
imp 5944 80
all 5945
imp 5946 80
= 326 2897
imp 5948 80
all 5949
imp 5950 80
+ 2902 118
= 17 5952
imp 5953 80
all 5954
imp 5955 80
imp 5956 80
imp 5951 5957
imp 5958 80
imp 5959 80
imp 2925 5960
imp 5961 80
imp 5962 80
imp 230 5963
imp 5964 80
imp 5965 80
all 5966
imp 5967 80
imp 5968 80
all 5969
imp 5970 80
= 372 2897
imp 5972 80
all 5973
imp 5974 80
+ 2902 103
= 17 5976
imp 5977 80
all 5978
imp 5979 80
imp 5980 80
imp 5975 5981
imp 5982 80
imp 5983 80
imp 2952 5984
imp 5985 80
imp 5986 80
imp 230 5987
imp 5988 80
imp 5989 80
all 5990
imp 5991 80
imp 5992 80
all 5993
imp 5994 80
imp 5995 398
imp 5971 5996
imp 5947 5997
imp 2565 5998
imp 2718 5999
imp 2869 6000
all 6001
all 6002
= 276 3045
imp 6004 80
all 6005
imp 6006 80
+ 3050 207
= 17 6008
imp 6009 80
all 6010
imp 6011 80
imp 6012 80
imp 6007 6013
imp 6014 80
imp 6015 80
imp 3042 6016
imp 6017 80
imp 6018 80
imp 230 6019
imp 6020 80
imp 6021 80
all 6022
imp 6023 80
imp 6024 80
all 6025
imp 6026 80
= 326 3045
imp 6028 80
all 6029
imp 6030 80
+ 3050 118
= 17 6032
imp 6033 80
all 6034
imp 6035 80
imp 6036 80
imp 6031 6037
imp 6038 80
imp 6039 80
imp 3073 6040
imp 6041 80
imp 6042 80
imp 230 6043
imp 6044 80
imp 6045 80
all 6046
imp 6047 80
imp 6048 80
all 6049
imp 6050 80
imp 3023 367
all 6052
all 6053
= 372 3045
imp 6055 80
all 6056
imp 6057 80
+ 3050 103
= 17 6059
imp 6060 80
all 6061
imp 6062 80
imp 6063 80
imp 6058 6064
imp 6065 80
imp 6066 80
imp 6054 6067
imp 6068 80
imp 6069 80
imp 230 6070
imp 6071 80
imp 6072 80
all 6073
imp 6074 80
imp 6075 80
all 6076
imp 6077 80
imp 6078 398
imp 6051 6079
imp 6027 6080
imp 213 6081
imp 2869 6082
imp 3018 6083
all 6084
all 6085
all 6086
= 276 3191
imp 6088 80
all 6089
imp 6090 80
+ 3196 207
= 17 6092
imp 6093 80
all 6094
imp 6095 80
imp 6096 80
imp 6091 6097
imp 6098 80
imp 6099 80
imp 3188 6100
imp 6101 80
imp 6102 80
imp 230 6103
imp 6104 80
imp 6105 80
all 6106
imp 6107 80
imp 6108 80
all 6109
imp 6110 80
imp 3169 321
all 6112
all 6113
= 326 3191
imp 6115 80
all 6116
imp 6117 80
+ 3196 118
= 17 6119
imp 6120 80
all 6121
imp 6122 80
imp 6123 80
imp 6118 6124
imp 6125 80
imp 6126 80
imp 6114 6127
imp 6128 80
imp 6129 80
imp 230 6130
imp 6131 80
imp 6132 80
all 6133
imp 6134 80
imp 6135 80
all 6136
imp 6137 80
imp 3169 367
all 6139
all 6140
= 372 3191
imp 6142 80
all 6143
imp 6144 80
+ 3196 103
= 17 6146
imp 6147 80
all 6148
imp 6149 80
imp 6150 80
imp 6145 6151
imp 6152 80
imp 6153 80
imp 6141 6154
imp 6155 80
imp 6156 80
imp 230 6157
imp 6158 80
imp 6159 80
all 6160
imp 6161 80
imp 6162 80
all 6163
imp 6164 80
imp 6165 398
imp 6138 6166
imp 6111 6167
imp 213 6168
imp 211 6169
imp 3164 6170
all 6171
all 6172
all 6173
all 6174
spec 5747 818 1164
spec 6175 231 6176
spec 6087 251 6177
spec 6003 277 6178
spec 5923 351 6179
spec 5865 622 6180
mp 820 6181 1164
mp 822 6182 1164
mp 824 6183 1164
mp 880 6184 1164
mp 925 6185 1164
mp 971 6186 1164
= 351 1
= 4170 1
+ 1 103
+ 6190 17
= 6191 5857
refl 118
law 6193
subst 3755 118 277 1164 6194
+ 251 1
+ 6196 17
= 6197 5857
subst 1113 17 351 1164 1497
+ 5857 1
= 6200 5857
subst 1137 5 0 1164 3829
+ 5857 0
= 6203 1
+ 351 277
= 1 5857
+ 1 251
= 6196 6207
spec 15 277 1164
spec 6208 351 6209
refl 4389
law 6211
subst 6206 4389 6205 6210 6212
+ 6205 0
add0 6205
law 6215
= 6203 3660
+ 4389 0
refl 6218
law 6219
subst 6217 4389 6205 6210 6220
subst 6204 6214 6205 6216 6221
subst 6204 6205 4389 6213 6222
subst 6201 0 5 6202 6223
subst 6198 351 17 6199 6224
subst 6192 277 118 6195 6225
subst 6189 1034 4389 6226 1164
= 1 4170
+ 3650 5
= 6229 351
refl 207
law 6231
subst 3776 207 0 1164 6232
+ 2 5
= 6234 351
subst 1489 103 0 1164 1491
+ 1791 1
= 6237 351
subst 3836 1 622 1164 3838
+ 1791 351
= 6240 1
+ 0 622
spec 3 622 1164
+ 1 351
= 6240 6244
+ 1791 622
refl 6246
law 6247
subst 6245 1791 0 3641 6248
subst 6241 6242 622 6243 6249
subst 6238 622 1 6239 6250
subst 6235 0 103 6236 6251
subst 6230 0 207 6233 6252
refl 1033
law 6254
subst 6228 1033 622 6253 6255
subst 6188 1033 4389 6227 6256
refl 622
law 6258
subst 1208 622 4389 6257 6259
mp 5832 6187 6260
intro 6261
mp 1188 1164 1164
intro 6263
intro 6264
mp 5829 1164 6265
intro 6266
dne 6267
mp 1188 6262 6268
intro 6269
mp 804 1164 1164
intro 6271
intro 6272
mp 5829 1164 6273
intro 6274
dne 6275
mp 804 6270 6276
intro 6277
mp 5827 1164 1164
mp 5830 6278 6279
mp 80 1164 6280
intro 6281
= 6196 0
imp 6283 80
all 6284
imp 6285 80
= 588 251
imp 6287 80
all 6288
imp 6289 80
= 588 231
imp 6291 80
all 6292
imp 6293 80
+ 231 1
= 6295 5
imp 6296 80
all 6297
imp 6298 80
imp 6299 753
imp 6294 6300
spec 1261 277 1262
spec 6301 0 6302
imp 2589 5845
imp 6304 80
imp 6305 80
imp 230 6306
imp 6307 80
imp 6308 80
all 6309
imp 6310 80
imp 6311 80
all 6312
imp 6313 80
imp 6314 753
imp 765 2739
all 6316
all 6317
imp 6318 783
imp 6319 80
imp 6320 80
imp 230 6321
imp 6322 80
imp 6323 80
all 6324
imp 6325 80
imp 6326 80
all 6327
imp 6328 80
imp 6329 753
all 6330
= 588 973
imp 6332 80
all 6333
imp 6334 80
spec 798 818 1164
= 0 818
imp 6337 80
= 2 973
imp 6339 80
all 6340
imp 6341 80
spec 1413 818 1414
spec 88 818 1164
mp 6342 6343 6344
subst 182 0 818 1164 1419
mp 819 1164 6346
intro 6347
mp 6338 6345 6348
mp 6335 6336 6349
spec 6331 973 6350
spec 6315 277 6351
mp 880 6352 1164
mp 6290 6303 6353
+ 5857 351
+ 6355 1
= 6356 0
imp 6357 80
all 6358
imp 6359 80
= 6196 6355
imp 6361 80
all 6362
imp 6363 80
+ 231 251
+ 6365 277
= 6295 6366
imp 6367 80
all 6368
imp 6369 80
+ 6366 1
= 6371 5
imp 6372 80
all 6373
imp 6374 80
imp 6375 6299
imp 6370 6376
+ 818 1
= 6378 17
imp 6379 80
all 6380
imp 6381 80
= 6378 5
imp 6383 80
all 6384
imp 6385 80
imp 99 6386
imp 6382 6387
all 6388
+ 4389 622
spec 116 277 1164
spec 6389 6390 6391
spec 6377 0 6392
+ 277 4250
= 6394 6390
spec 6362 4250 1164
+ 251 4389
= 6397 1
+ 622 6205
= 1 6355
= 6355 1
+ 6205 622
+ 277 251
+ 6403 351
= 6404 1
+ 622 277
+ 351 6406
+ 351 1
+ 277 6408
+ 277 1
+ 351 6410
= 6409 6411
+ 251 8
+ 5 6196
= 6413 6414
all 6415
spec 34 351 1164
spec 6416 622 6417
spec 6412 277 6418
+ 277 622
+ 351 6420
+ 251 351
+ 277 6422
= 6423 6410
spec 6208 622 6209
refl 6421
law 6426
subst 6424 6420 6406 6425 6427
+ 6403 1
+ 277 6196
= 6429 6430
+ 251 5
+ 6432 1
= 6433 6413
all 6434
spec 23 351 1164
spec 6435 277 6436
spec 6431 622 6437
subst 6405 6421 6407 6428 6438
subst 6405 6407 6399 6419 6439
= 6355 6244
refl 6390
law 6442
subst 6441 4389 6205 6210 6443
subst 6401 6402 6399 6440 6444
subst 6400 6390 6399 6445 6443
+ 622 351
+ 277 6447
+ 251 6205
= 6449 1
+ 622 4389
+ 351 5857
= 6452 6408
refl 6451
law 6454
subst 6453 4389 6205 6210 6455
+ 251 6408
+ 351 6196
= 6457 6458
+ 231 8
+ 5 6295
= 6460 6461
all 6462
spec 34 277 1164
spec 6463 622 6464
spec 6459 351 6465
subst 6450 6451 6399 6456 6466
= 6397 6196
+ 1 277
= 6410 6469
spec 15 351 1164
spec 6470 622 6471
refl 6394
law 6473
subst 6468 4250 6447 6472 6474
subst 6398 6448 6399 6467 6475
subst 6398 6399 6390 6446 6476
mp 6395 6396 6477
intro 6478
mp 6364 6393 6479
= 6390 0
imp 6401 6375
spec 101 6390 1164
spec 6482 0 6483
= 6191 6355
= 6197 6355
= 6200 6355
subst 1137 5 622 1164 3829
subst 6487 622 5 6488 6443
subst 6486 351 17 6199 6489
subst 6485 277 118 6195 6490
subst 6189 1034 6390 6491 1164
= 6229 0
= 6234 0
= 6237 0
+ 1791 0
= 6496 1
= 6496 3660
refl 6496
law 6499
subst 6498 1791 0 3641 6500
subst 6497 1791 0 3641 6501
subst 6495 0 1 3839 6502
subst 6494 0 103 6236 6503
subst 6493 0 207 6233 6504
subst 6228 1033 0 6505 6255
subst 1410 1033 6390 6492 6506
subst 182 0 6390 6507 1419
mp 6481 6484 6508
mp 6360 6480 6509
mp 6286 6354 6510
mp 1238 1239 6511
intro 6512
mp 182 1164 1164
intro 6514
intro 6515
mp 5825 1164 6516
intro 6517
dne 6518
mp 182 6513 6519
intro 6520
mp 5824 1164 1164
intro 6522
intro 6523
mp 5825 1164 6524
intro 6525
dne 6526
mp 5824 6521 6527
intro 6528
mp 5826 6529 1164
mp 80 1164 6530
intro 6531
mp 5827 6282 6532
intro 6533
dne 6534
intro 6535
= 126 1
= 139 0
= 103 1
imp 6539 805
imp 6540 80
imp 6541 80
imp 212 178
imp 6543 80
imp 6542 6544
imp 6538 6545
imp 6537 6546
all 6547
spec 816 5 1164
spec 6548 1 6549
spec 814 622 6550
mp 1023 6551 1164
mp 1024 6552 1164
mp 5831 6536 6553
intro 6554
mp 5819 1164 1164
intro 6556
intro 6557
mp 5821 1164 6558
intro 6559
dne 6560
mp 5819 6555 6561
intro 6562
mp 212 1164 1164
intro 6564
intro 6565
mp 5821 1164 6566
intro 6567
dne 6568
mp 212 6563 6569
intro 6570
mp 5818 1164 1164
mp 5822 6571 6572
mp 80 1164 6573
intro 6574
= 4250 277
= 4389 1
imp 6577 80
imp 6314 6578
imp 2672 6579
imp 2645 6580
imp 2565 6581
imp 822 6582
imp 820 6583
imp 2801 5878
imp 6585 80
imp 6586 80
imp 230 6587
imp 6588 80
imp 6589 80
all 6590
imp 6591 80
imp 6592 80
all 6593
imp 6594 80
imp 2742 5902
imp 6596 80
imp 6597 80
imp 230 6598
imp 6599 80
imp 6600 80
all 6601
imp 6602 80
imp 6603 80
all 6604
imp 6605 80
= 6432 1
imp 6607 80
imp 6606 6608
imp 6595 6609
imp 2798 6610
imp 2718 6611
imp 820 6612
imp 2565 6613
all 6614
imp 2925 5936
imp 6616 80
imp 6617 80
imp 230 6618
imp 6619 80
imp 6620 80
all 6621
imp 6622 80
imp 6623 80
all 6624
imp 6625 80
imp 2952 5960
imp 6627 80
imp 6628 80
imp 230 6629
imp 6630 80
imp 6631 80
all 6632
imp 6633 80
imp 6634 80
all 6635
imp 6636 80
imp 2893 5984
imp 6638 80
imp 6639 80
imp 230 6640
imp 6641 80
imp 6642 80
all 6643
imp 6644 80
imp 6645 80
all 6646
imp 6647 80
imp 6648 398
imp 6637 6649
imp 6626 6650
imp 2869 6651
imp 2565 6652
imp 2718 6653
all 6654
all 6655
imp 3073 6016
imp 6657 80
imp 6658 80
imp 230 6659
imp 6660 80
imp 6661 80
all 6662
imp 6663 80
imp 6664 80
all 6665
imp 6666 80
imp 3100 6040
imp 6668 80
imp 6669 80
imp 230 6670
imp 6671 80
imp 6672 80
all 6673
imp 6674 80
imp 6675 80
all 6676
imp 6677 80
imp 6678 6079
imp 6667 6679
imp 213 6680
imp 2718 6681
imp 2869 6682
all 6683
all 6684
all 6685
imp 3219 6100
imp 6687 80
imp 6688 80
imp 230 6689
imp 6690 80
imp 6691 80
all 6692
imp 6693 80
imp 6694 80
all 6695
imp 6696 80
imp 6697 6167
imp 213 6698
imp 211 6699
imp 3018 6700
all 6701
all 6702
all 6703
all 6704
spec 5747 231 1164
spec 6705 251 6706
spec 6686 818 6707
spec 6656 351 6708
spec 6615 622 6709
spec 6584 277 6710
mp 822 6711 1164
mp 824 6712 1164
mp 820 6713 1164
mp 925 6714 1164
mp 971 6715 1164
mp 880 6716 1164
= 6191 251
= 6197 251
+ 251 0
+ 6720 1
= 6721 251
+ 6720 0
= 6723 1
+ 277 0
add0 277
law 6726
= 6723 3660
+ 6725 0
refl 6729
law 6730
subst 6728 6725 277 6727 6731
subst 6724 6725 277 6727 6732
subst 6722 0 5 6202 6733
subst 6719 0 17 3880 6734
subst 6718 277 118 6195 6735
subst 6189 1034 277 6736 1164
= 6229 4389
= 6234 4389
subst 1489 103 351 1164 1491
+ 0 277
+ 6741 1
= 6742 4389
+ 6741 351
= 6744 1
= 1 4389
refl 4250
law 6747
subst 6746 4250 6447 6472 6748
= 6744 6244
+ 0 351
spec 3 351 1164
+ 6751 622
refl 6753
law 6754
subst 6750 6751 351 6752 6755
subst 6745 4250 6447 6472 6756
subst 6745 6447 4250 6749 6757
subst 6743 622 1 6239 6758
subst 6739 351 103 6740 6759
subst 6738 0 207 6233 6760
subst 6228 1033 4250 6761 6255
subst 6577 1033 277 6737 6762
mp 6576 6717 6763
intro 6764
mp 1188 6765 6268
intro 6766
mp 804 6767 6276
intro 6768
mp 5830 6769 6279
mp 80 1164 6770
intro 6771
= 6420 351
imp 2621 5845
imp 6774 80
imp 6775 80
imp 230 6776
imp 6777 80
imp 6778 80
all 6779
imp 6780 80
imp 6781 80
all 6782
imp 6783 80
= 6422 1
imp 6785 80
imp 6784 6786
imp 2672 6787
imp 2618 6788
imp 820 6789
imp 822 6790
imp 2565 6791
imp 2774 5902
imp 6793 80
imp 6794 80
imp 230 6795
imp 6796 80
imp 6797 80
all 6798
imp 6799 80
imp 6800 80
all 6801
imp 6802 80
imp 6803 5916
imp 6595 6804
imp 2771 6805
imp 2565 6806
imp 820 6807
imp 2718 6808
all 6809
imp 2925 5984
imp 6811 80
imp 6812 80
imp 230 6813
imp 6814 80
imp 6815 80
all 6816
imp 6817 80
imp 6818 80
all 6819
imp 6820 80
imp 6821 398
imp 6637 6822
imp 5947 6823
imp 2718 6824
imp 2565 6825
imp 2869 6826
all 6827
all 6828
imp 6027 6679
imp 213 6830
imp 2718 6831
imp 3018 6832
all 6833
all 6834
all 6835
spec 6175 251 6176
spec 6836 231 6837
spec 6829 277 6838
spec 6810 622 6839
spec 6792 351 6840
mp 820 6841 1164
mp 824 6842 1164
mp 822 6843 1164
mp 880 6844 1164
mp 971 6845 1164
mp 925 6846 1164
= 1 277
= 277 1
= 6191 6422
= 6197 6422
= 6721 6422
+ 6720 351
= 6853 1
= 1 6422
refl 6420
law 6856
subst 6855 6420 6406 6425 6857
= 6853 6244
+ 6725 622
refl 6860
law 6861
subst 6859 6725 277 6727 6862
subst 6854 6420 6406 6425 6863
subst 6854 6406 6420 6858 6864
subst 6852 622 5 6488 6865
subst 6851 0 17 3880 6866
subst 6850 277 118 6195 6867
subst 6189 1034 6420 6868 1164
= 6229 277
= 6234 277
= 6742 277
+ 6741 0
= 6873 1
+ 351 0
add0 351
law 6876
= 6873 3660
+ 6751 0
refl 6879
law 6880
subst 6878 6751 351 6752 6881
subst 6874 6875 351 6877 6882
subst 6872 0 1 3839 6883
subst 6871 351 103 6740 6884
subst 6870 0 207 6233 6885
subst 6228 1033 351 6886 6255
subst 6849 1033 6420 6869 6887
refl 351
law 6889
subst 6848 351 6420 6888 6890
mp 6773 6847 6891
intro 6892
mp 182 6893 6519
intro 6894
mp 5824 6895 6527
intro 6896
mp 5826 6897 1164
mp 80 1164 6898
intro 6899
mp 5827 6772 6900
intro 6901
dne 6902
intro 6903
mp 5831 6904 6553
intro 6905
mp 809 1164 1164
intro 6907
intro 6908
mp 5816 1164 6909
intro 6910
dne 6911
mp 809 6906 6912
intro 6913
mp 5814 1164 1164
intro 6915
intro 6916
mp 5816 1164 6917
intro 6918
dne 6919
mp 5814 6914 6920
intro 6921
mp 5817 6922 1164
mp 80 1164 6923
intro 6924
mp 5818 6575 6925
intro 6926
dne 6927
intro 6928
imp 1553 213
imp 6930 80
imp 6931 80
imp 6539 80
imp 210 6933
imp 6934 80
imp 6932 6935
imp 4069 6936
imp 1488 6937
= 1436 1
* 207 5
= 6940 0
= 207 1
imp 6942 805
imp 6943 80
imp 6944 80
imp 208 178
imp 6946 80
imp 6945 6947
imp 6941 6948
imp 6939 6949
all 6950
spec 816 103 1164
spec 6951 17 6952
spec 6938 351 6953
mp 1013 6954 1164
mp 1015 6955 1164
mp 5823 6929 6956
intro 6957
mp 5809 1164 1164
intro 6959
intro 6960
mp 5811 1164 6961
intro 6962
dne 6963
mp 5809 6958 6964
intro 6965
mp 208 1164 1164
intro 6967
intro 6968
mp 5811 1164 6969
intro 6970
dne 6971
mp 208 6966 6972
intro 6973
mp 5808 1164 1164
mp 5812 6974 6975
mp 80 1164 6976
intro 6977
= 6191 277
subst 3755 118 0 1164 6194
+ 2 17
= 6981 277
subst 6872 0 5 6202 6883
subst 6982 351 17 6199 6983
subst 6979 0 118 6980 6984
subst 6189 1034 351 6985 1164
= 6229 6422
subst 3776 207 277 1164 6232
+ 6196 5
= 6989 6422
subst 6852 622 1 6239 6865
subst 6990 0 103 6236 6991
subst 6987 277 207 6988 6992
subst 6228 1033 6420 6993 6255
subst 6785 1033 351 6986 6994
mp 6773 6847 6995
intro 6996
mp 1188 6997 6268
intro 6998
mp 804 6999 6276
intro 7000
mp 5830 7001 6279
mp 80 1164 7002
intro 7003
= 1 251
= 251 1
= 6191 4389
= 6981 4389
subst 6743 622 5 6488 6758
subst 7008 351 17 6199 7009
subst 7007 0 118 6980 7010
subst 6189 1034 4250 7011 1164
= 6229 251
= 6989 251
subst 6722 0 1 3839 6733
subst 7014 0 103 6236 7015
subst 7013 277 207 6988 7016
subst 6228 1033 277 7017 6255
subst 7006 1033 4250 7012 7018
refl 277
law 7020
subst 7005 277 4250 7019 7021
mp 6576 6717 7022
intro 7023
mp 182 7024 6519
intro 7025
mp 5824 7026 6527
intro 7027
mp 5826 7028 1164
mp 80 1164 7029
intro 7030
mp 5827 7004 7031
intro 7032
dne 7033
intro 7034
mp 5831 7035 6553
intro 7036
mp 5819 7037 6561
intro 7038
mp 212 7039 6569
intro 7040
mp 5822 7041 6572
mp 80 1164 7042
intro 7043
= 6191 0
= 6981 0
subst 6495 0 5 6202 6502
subst 7046 0 17 3880 7047
subst 7045 0 118 6980 7048
subst 6189 1034 0 7049 1164
= 6229 6355
= 6989 6355
subst 6487 622 1 6239 6443
subst 7052 351 103 6740 7053
subst 7051 277 207 6988 7054
subst 6228 1033 6390 7055 6255
subst 6401 1033 0 7050 7056
mp 6481 6484 7057
mp 6360 6480 7058
mp 6286 6354 7059
mp 1238 1239 7060
intro 7061
mp 1188 7062 6268
intro 7063
mp 804 7064 6276
intro 7065
mp 5830 7066 6279
mp 80 1164 7067
intro 7068
= 6191 351
= 6981 351
subst 6238 622 5 6488 6250
subst 7071 0 17 3880 7072
subst 7070 0 118 6980 7073
subst 6189 1034 622 7074 1164
= 6229 5857
= 6989 5857
subst 6201 0 1 3839 6223
subst 7077 351 103 6740 7078
subst 7076 277 207 6988 7079
subst 6228 1033 4389 7080 6255
subst 5858 1033 622 7075 7081
mp 5832 6187 7082
intro 7083
mp 182 7084 6519
intro 7085
mp 5824 7086 6527
intro 7087
mp 5826 7088 1164
mp 80 1164 7089
intro 7090
mp 5827 7069 7091
intro 7092
dne 7093
intro 7094
mp 5831 7095 6553
intro 7096
mp 809 7097 6912
intro 7098
mp 5814 7099 6920
intro 7100
mp 5817 7101 1164
mp 80 1164 7102
intro 7103
mp 5818 7044 7104
intro 7105
dne 7106
intro 7107
mp 5823 7108 6956
intro 7109
mp 210 1164 1164
intro 7111
intro 7112
mp 5806 1164 7113
intro 7114
dne 7115
mp 210 7110 7116
intro 7117
mp 5805 1164 1164
intro 7119
intro 7120
mp 5806 1164 7121
intro 7122
dne 7123
mp 5805 7118 7124
intro 7125
mp 5807 7126 1164
mp 80 1164 7127
intro 7128
mp 5808 6978 7129
intro 7130
dne 7131
intro 7132
= 2228 1
= 540 1
imp 7135 209
imp 7136 80
imp 7137 80
imp 6942 80
imp 1004 7139
imp 7140 80
imp 7138 7141
imp 4059 7142
imp 7134 7143
+ 622 5
= 7145 1
* 622 5
= 7147 0
= 622 1
imp 7149 805
imp 7150 80
imp 7151 80
imp 1853 178
imp 7153 80
imp 7152 7154
imp 7148 7155
imp 7146 7156
all 7157
spec 816 207 1164
spec 7158 118 7159
spec 7144 277 7160
mp 1001 7161 1164
mp 1003 7162 1164
mp 5813 7133 7163
intro 7164
mp 1025 1164 1164
intro 7166
intro 7167
mp 1027 1164 7168
intro 7169
dne 7170
mp 1025 7165 7171
intro 7172
mp 1024 1164 1164
intro 7174
intro 7175
mp 1027 1164 7176
intro 7177
dne 7178
mp 1024 7173 7179
intro 7180
mp 1028 1164 1164
intro 7182
intro 7183
mp 1030 1164 7184
intro 7185
dne 7186
mp 1028 7181 7187
intro 7188
mp 1023 1164 1164
intro 7190
intro 7191
mp 1030 1164 7192
intro 7193
dne 7194
mp 1023 7189 7195
intro 7196
mp 1031 7197 1164
intro 7198
mp 1016 1164 1164
intro 7200
intro 7201
mp 1018 1164 7202
intro 7203
dne 7204
mp 1016 7199 7205
intro 7206
mp 1015 1164 1164
intro 7208
intro 7209
mp 1018 1164 7210
intro 7211
dne 7212
mp 1015 7207 7213
intro 7214
mp 1019 1164 1164
intro 7216
intro 7217
mp 1021 1164 7218
intro 7219
dne 7220
mp 1019 7215 7221
intro 7222
mp 1013 1164 1164
intro 7224
intro 7225
mp 1021 1164 7226
intro 7227
dne 7228
mp 1013 7223 7229
intro 7230
mp 1022 7231 1164
intro 7232
mp 1005 1164 1164
intro 7234
intro 7235
mp 1007 1164 7236
intro 7237
dne 7238
mp 1005 7233 7239
intro 7240
mp 1003 1164 1164
intro 7242
intro 7243
mp 1007 1164 7244
intro 7245
dne 7246
mp 1003 7241 7247
intro 7248
mp 1008 1164 1164
intro 7250
intro 7251
mp 1010 1164 7252
intro 7253
dne 7254
mp 1008 7249 7255
intro 7256
mp 1001 1164 1164
intro 7258
intro 7259
mp 1010 1164 7260
intro 7261
dne 7262
mp 1001 7257 7263
intro 7264
mp 1011 7265 1164
intro 7266
intro 7267
intro 7268
intro 7269
intro 7270
intro 7271
intro 7272
intro 7273
intro 7274
intro 7275
intro 7276
gen 7277
gen 7278
gen 7279
gen 7280
gen 7281
gen 7282
gen 7283
gen 7284
gen 7285
gen 7286
gen 7287
gen 7288
gen 7289
intro 7290
gen 7291
mp 1061 5804 7292
intro 7293
= 103 104
= 1 1815
refl 1806
law 7297
subst 7296 1806 17 3613 7298
subst 7295 0 5 6202 7299
subst 6539 18 1 1164 7300
mp 803 1164 7301
mp 804 7302 1164
intro 7303
mp 807 1164 7304
intro 7305
dne 7306
intro 7307
= 0 66
= 588 1014
imp 7310 80
all 7311
imp 7312 80
spec 3832 66 3833
= 588 3749
imp 7315 80
all 7316
imp 7317 80
imp 753 7318
imp 1247 7319
spec 760 17 1164
spec 7320 5 7321
imp 3857 80
= 2 103
imp 7324 80
all 7325
imp 7326 80
spec 1413 17 1414
spec 88 17 1164
mp 7327 7328 7329
subst 182 0 17 1164 1419
mp 809 1164 7331
intro 7332
mp 7323 7330 7333
mp 1118 7322 7334
= 0 5
imp 7336 80
= 2 17
imp 7338 80
all 7339
imp 7340 80
spec 1413 5 1414
spec 88 5 1164
mp 7341 7342 7343
subst 182 0 5 1164 1419
mp 804 1164 7345
intro 7346
mp 7337 7344 7347
mp 749 7335 7348
mp 7313 7314 7349
= 1 1014
refl 66
law 7352
subst 7351 66 0 1164 7353
mp 7309 7350 7354
intro 7355
dne 7356
mp 804 7308 7357
mp 811 1164 7358
intro 7359
= 17 42
= 1 2230
refl 1438
law 7363
subst 7362 1438 5 3638 7364
subst 7361 0 17 3880 7365
subst 803 18 1 1164 7366
mp 95 6907 7367
intro 7368
mp 811 1164 7369
intro 7370
mp 5815 7360 7371
intro 7372
dne 7373
intro 7374
intro 7375
intro 7376
gen 7377
gen 7378
gen 7379
mp 817 7294 7380
intro 7381
+ 17 17
= 7383 17
= 104 0
imp 7385 80
all 7386
imp 7387 80
= 119 5
imp 7389 80
all 7390
imp 7391 80
imp 7392 753
imp 1247 7393
spec 1261 17 1262
spec 7394 0 7395
= 372 1290
imp 7397 80
all 7398
imp 7399 80
+ 1295 103
= 17 7401
imp 7402 80
all 7403
imp 7404 80
imp 7405 80
imp 7400 7406
imp 7407 80
imp 7408 80
imp 1287 7409
imp 7410 80
imp 7411 80
imp 230 7412
imp 7413 80
imp 7414 80
all 7415
imp 7416 80
imp 7417 80
all 7418
imp 7419 80
imp 7420 753
imp 765 1335
all 7422
all 7423
imp 7424 783
imp 7425 80
imp 7426 80
imp 230 7427
imp 7428 80
imp 7429 80
all 7430
imp 7431 80
imp 7432 80
all 7433
imp 7434 80
imp 7435 753
all 7436
= 588 540
imp 7438 80
all 7439
imp 7440 80
spec 798 207 1164
= 0 207
imp 7443 80
= 2 540
imp 7445 80
all 7446
imp 7447 80
spec 1413 207 1414
spec 88 207 1164
mp 7448 7449 7450
subst 182 0 207 1164 1419
mp 208 1164 7452
intro 7453
mp 7444 7451 7454
mp 7441 7442 7455
spec 7437 540 7456
spec 7421 17 7457
mp 305 7458 1164
mp 1118 7396 7459
+ 1233 1
= 7461 1464
imp 7462 80
all 7463
imp 7464 80
+ 118 5
+ 7466 1
= 7467 1438
imp 7468 80
all 7469
imp 7470 80
imp 7471 1243
= 1437 18
imp 7473 80
all 7474
imp 7475 80
= 1252 17
imp 7477 80
all 7478
imp 7479 80
imp 7476 7480
all 7481
spec 157 17 1164
spec 7482 0 7483
spec 7472 17 7484
= 7383 2230
= 1233 1
= 1430 5
imp 7488 80
all 7489
imp 7490 80
imp 7487 7491
spec 101 7383 1164
spec 7492 2230 7493
= 1 1464
spec 3 17 1164
refl 2230
law 7497
subst 7495 2230 17 7496 7498
subst 7487 17 2230 7499 1164
mp 7486 7494 7500
mp 7465 7485 7501
mp 7388 7460 7502
mp 1238 1239 7503
intro 7504
= 1012 1
subst 1113 17 1 1164 1497
subst 7506 1 17 7507 1164
= 1233 104
subst 1113 17 5 1164 1497
subst 1137 5 17 7510 3829
refl 7383
law 7512
subst 7509 17 5 7511 7513
subst 7487 18 17 7508 7514
mp 7384 7505 7515
intro 7516
imp 274 385
imp 7518 80
imp 7519 80
imp 230 7520
imp 7521 80
imp 7522 80
all 7523
imp 7524 80
imp 7525 80
all 7526
imp 7527 80
imp 7420 6539
imp 1315 7529
= 326 1340
imp 7531 80
all 7532
imp 7533 80
+ 1345 118
= 17 7535
imp 7536 80
all 7537
imp 7538 80
imp 7539 80
imp 7534 7540
imp 7541 80
imp 7542 80
imp 1338 7543
imp 7544 80
imp 7545 80
imp 230 7546
imp 7547 80
imp 7548 80
all 7549
imp 7550 80
imp 7551 80
all 7552
imp 7553 80
imp 1365 95
imp 7554 7555
all 7556
imp 673 1382
all 7558
all 7559
imp 7560 728
imp 7561 80
imp 7562 80
imp 230 7563
imp 7564 80
imp 7565 80
all 7566
imp 7567 80
imp 7568 80
all 7569
imp 7570 80
imp 7560 692
imp 7572 80
imp 7573 80
imp 230 7574
imp 7575 80
imp 7576 80
all 7577
imp 7578 80
imp 7579 80
all 7580
imp 7581 80
imp 7582 95
imp 7571 7583
all 7584
all 7585
spec 744 207 1164
spec 7586 540 7587
spec 7557 17 7588
spec 7530 1 7589
mp 305 7590 1164
imp 1268 1682
all 7592
all 7593
imp 7594 1517
imp 7595 80
imp 7596 80
imp 230 7597
imp 7598 80
imp 7599 80
all 7600
imp 7601 80
imp 7602 80
all 7603
imp 7604 80
subst 3776 207 103 1164 6232
subst 7605 103 207 7606 1164
mp 7528 7591 7607
mp 803 7517 7608
intro 7609
imp 274 339
imp 7611 80
imp 7612 80
imp 230 7613
imp 7614 80
imp 7615 80
all 7616
imp 7617 80
imp 7618 80
all 7619
imp 7620 80
spec 7530 5 7589
mp 305 7622 1164
imp 7594 1729
imp 7624 80
imp 7625 80
imp 230 7626
imp 7627 80
imp 7628 80
all 7629
imp 7630 80
imp 7631 80
all 7632
imp 7633 80
subst 3776 207 118 1164 6232
subst 7634 118 207 7635 1164
mp 7621 7623 7636
mp 37 7610 7637
intro 7638
mp 412 1164 1164
intro 7640
intro 7641
mp 414 1164 7642
intro 7643
dne 7644
mp 412 7639 7645
intro 7646
mp 411 1164 1164
intro 7648
intro 7649
mp 414 1164 7650
intro 7651
dne 7652
mp 411 7647 7653
intro 7654
mp 415 7655 1164
intro 7656
imp 1826 7409
imp 7658 80
imp 7659 80
imp 230 7660
imp 7661 80
imp 7662 80
all 7663
imp 7664 80
imp 7665 80
all 7666
imp 7667 80
imp 7506 1230
imp 7668 7669
imp 1851 7670
imp 1315 7671
imp 211 7672
imp 209 7673
imp 1852 7674
imp 1857 7543
imp 7676 80
imp 7677 80
imp 230 7678
imp 7679 80
imp 7680 80
all 7681
imp 7682 80
imp 7683 80
all 7684
imp 7685 80
imp 1871 1354
imp 7687 80
imp 7688 80
imp 230 7689
imp 7690 80
imp 7691 80
all 7692
imp 7693 80
imp 7694 80
all 7695
imp 7696 80
= 7466 1
imp 7698 1933
imp 7697 7699
imp 7686 7700
imp 1552 7701
imp 209 7702
imp 1852 7703
imp 1854 7704
all 7705
= 276 1564
imp 7707 80
all 7708
imp 7709 80
+ 1569 207
= 17 7711
imp 7712 80
all 7713
imp 7714 80
imp 7715 80
imp 7710 7716
imp 7717 80
imp 7718 80
imp 1562 7719
imp 7720 80
imp 7721 80
imp 230 7722
imp 7723 80
imp 7724 80
all 7725
imp 7726 80
imp 7727 80
all 7728
imp 7729 80
imp 1975 1578
imp 7731 80
imp 7732 80
imp 230 7733
imp 7734 80
imp 7735 80
all 7736
imp 7737 80
imp 7738 80
all 7739
imp 7740 80
imp 2002 1602
imp 7742 80
imp 7743 80
imp 230 7744
imp 7745 80
imp 7746 80
all 7747
imp 7748 80
imp 7749 80
all 7750
imp 7751 80
imp 397 2075
imp 7752 7753
imp 7741 7754
imp 7730 7755
imp 1852 7756
imp 1854 7757
imp 1946 7758
all 7759
all 7760
= 276 2100
imp 7762 80
all 7763
imp 7764 80
+ 2105 207
= 17 7766
imp 7767 80
all 7768
imp 7769 80
imp 7770 80
imp 7765 7771
imp 7772 80
imp 7773 80
imp 2096 7774
imp 7775 80
imp 7776 80
imp 230 7777
imp 7778 80
imp 7779 80
all 7780
imp 7781 80
imp 7782 80
all 7783
imp 7784 80
= 326 2100
imp 7786 80
all 7787
imp 7788 80
+ 2105 118
= 17 7790
imp 7791 80
all 7792
imp 7793 80
imp 7794 80
imp 7789 7795
imp 7796 80
imp 7797 80
imp 2128 7798
imp 7799 80
imp 7800 80
imp 230 7801
imp 7802 80
imp 7803 80
all 7804
imp 7805 80
imp 7806 80
all 7807
imp 7808 80
imp 2093 367
all 7810
all 7811
= 372 2100
imp 7813 80
all 7814
imp 7815 80
+ 2105 103
= 17 7817
imp 7818 80
all 7819
imp 7820 80
imp 7821 80
imp 7816 7822
imp 7823 80
imp 7824 80
imp 7812 7825
imp 7826 80
imp 7827 80
imp 230 7828
imp 7829 80
imp 7830 80
all 7831
imp 7832 80
imp 7833 80
all 7834
imp 7835 80
= 277 103
imp 7837 80
imp 2233 7838
imp 7839 80
imp 397 7840
imp 7836 7841
imp 7809 7842
imp 7785 7843
imp 213 7844
imp 1946 7845
imp 2089 7846
all 7847
all 7848
all 7849
= 276 2260
imp 7851 80
all 7852
imp 7853 80
+ 2265 207
= 17 7855
imp 7856 80
all 7857
imp 7858 80
imp 7859 80
imp 7854 7860
imp 7861 80
imp 7862 80
imp 2257 7863
imp 7864 80
imp 7865 80
imp 230 7866
imp 7867 80
imp 7868 80
all 7869
imp 7870 80
imp 7871 80
all 7872
imp 7873 80
imp 2254 321
all 7875
all 7876
= 326 2260
imp 7878 80
all 7879
imp 7880 80
+ 2265 118
= 17 7882
imp 7883 80
all 7884
imp 7885 80
imp 7886 80
imp 7881 7887
imp 7888 80
imp 7889 80
imp 7877 7890
imp 7891 80
imp 7892 80
imp 230 7893
imp 7894 80
imp 7895 80
all 7896
imp 7897 80
imp 7898 80
all 7899
imp 7900 80
imp 2254 367
all 7902
all 7903
= 372 2260
imp 7905 80
all 7906
imp 7907 80
+ 2265 103
= 17 7909
imp 7910 80
all 7911
imp 7912 80
imp 7913 80
imp 7908 7914
imp 7915 80
imp 7916 80
imp 7904 7917
imp 7918 80
imp 7919 80
imp 230 7920
imp 7921 80
imp 7922 80
all 7923
imp 7924 80
imp 7925 80
all 7926
imp 7927 80
= 251 118
= 251 103
imp 7930 80
imp 7929 7931
imp 7932 80
imp 397 7933
imp 7928 7934
imp 7901 7935
imp 7874 7936
imp 213 7937
imp 211 7938
imp 824 7939
all 7940
all 7941
all 7942
all 7943
imp 2410 271
all 7945
all 7946
= 276 2416
imp 7948 80
all 7949
imp 7950 80
+ 2421 207
= 17 7952
imp 7953 80
all 7954
imp 7955 80
imp 7956 80
imp 7951 7957
imp 7958 80
imp 7959 80
imp 7947 7960
imp 7961 80
imp 7962 80
imp 230 7963
imp 7964 80
imp 7965 80
all 7966
imp 7967 80
imp 7968 80
all 7969
imp 7970 80
imp 2410 321
all 7972
all 7973
= 326 2416
imp 7975 80
all 7976
imp 7977 80
+ 2421 118
= 17 7979
imp 7980 80
all 7981
imp 7982 80
imp 7983 80
imp 7978 7984
imp 7985 80
imp 7986 80
imp 7974 7987
imp 7988 80
imp 7989 80
imp 230 7990
imp 7991 80
imp 7992 80
all 7993
imp 7994 80
imp 7995 80
all 7996
imp 7997 80
imp 2410 367
all 7999
all 8000
= 372 2416
imp 8002 80
all 8003
imp 8004 80
+ 2421 103
= 17 8006
imp 8007 80
all 8008
imp 8009 80
imp 8010 80
imp 8005 8011
imp 8012 80
imp 8013 80
imp 8001 8014
imp 8015 80
imp 8016 80
imp 230 8017
imp 8018 80
imp 8019 80
all 8020
imp 8021 80
imp 8022 80
all 8023
imp 8024 80
imp 8025 416
imp 7998 8026
imp 7971 8027
imp 213 8028
imp 211 8029
imp 209 8030
all 8031
all 8032
all 8033
all 8034
all 8035
spec 8036 207 1164
spec 7944 118 8037
spec 7850 103 8038
spec 7761 17 8039
spec 7706 5 8040
spec 7675 1 8041
mp 209 8042 1164
mp 211 8043 1164
mp 213 8044 1164
mp 305 8045 1164
mp 350 8046 1164
mp 396 8047 1164
mp 397 8048 1164
mp 415 7657 8049
intro 8050
intro 8051
intro 8052
intro 8053
intro 8054
intro 8055
intro 8056
gen 8057
gen 8058
gen 8059
gen 8060
gen 8061
gen 8062
intro 8063
gen 8064
mp 801 7382 8065
intro 8066
imp 669 753
all 8068
imp 796 8069
all 8070
imp 583 753
all 8072
ind 796
imp 539 638
all 8075
all 8076
imp 8077 572
imp 8078 80
imp 8079 80
imp 230 8080
imp 8081 80
imp 8082 80
all 8083
imp 8084 80
imp 8085 80
all 8086
imp 8087 80
imp 8088 584
spec 586 5 1164
spec 8089 1 8090
mp 583 8091 1164
subst 3836 1 51 8092 3838
spec 83 51 1164
subst 753 51 1 8093 8094
intro 8095
gen 8096
mp 8073 8074 8097
= 160 980
imp 8099 80
all 8100
imp 8101 80
imp 8102 367
all 8103
all 8104
s 275
* 8106 5
s 8107
= 372 8108
imp 8109 80
all 8110
imp 8111 80
* 1 8108
+ 8113 103
= 17 8114
imp 8115 80
all 8116
imp 8117 80
imp 8118 80
imp 8112 8119
imp 8120 80
imp 8121 80
imp 8105 8122
imp 8123 80
imp 8124 80
imp 230 8125
imp 8126 80
imp 8127 80
all 8128
imp 8129 80
imp 8130 80
all 8131
imp 8132 80
= 160 351
imp 8134 80
all 8135
imp 8136 80
imp 8137 321
all 8138
all 8139
* 617 5
s 8141
= 372 8142
imp 8143 80
all 8144
imp 8145 80
* 1 8142
+ 8147 103
= 17 8148
imp 8149 80
all 8150
imp 8151 80
imp 8152 80
imp 8146 8153
imp 8154 80
imp 8155 80
imp 8140 8156
imp 8157 80
imp 8158 80
imp 230 8159
imp 8160 80
imp 8161 80
all 8162
imp 8163 80
imp 8164 80
all 8165
imp 8166 80
* 1 118
= 5 8168
imp 8169 80
imp 8167 8170
imp 8171 80
imp 8172 80
all 8173
imp 8174 80
imp 8133 8175
imp 621 321
all 8177
all 8178
imp 8179 658
imp 8180 80
imp 8181 80
imp 230 8182
imp 8183 80
imp 8184 80
all 8185
imp 8186 80
imp 8187 80
all 8188
imp 8189 80
imp 673 271
all 8191
all 8192
imp 8193 692
imp 8194 80
imp 8195 80
imp 230 8196
imp 8197 80
imp 8198 80
all 8199
imp 8200 80
imp 8201 80
all 8202
imp 8203 80
* 1 207
= 5 8205
imp 8206 80
imp 8204 8207
imp 8208 80
imp 8209 80
all 8210
imp 8211 80
imp 8190 8212
all 8213
spec 714 17 1164
spec 8214 5 8215
spec 8176 1 8216
mp 669 8217 1164
mp 705 1164 1164
intro 8219
intro 8220
mp 707 1164 8221
intro 8222
dne 8223
subst 1137 5 704 8224 3829
spec 760 1 1164
spec 759 103 8226
imp 8167 753
spec 8228 1 1164
mp 703 1164 1164
intro 8230
intro 8231
mp 707 1164 8232
intro 8233
dne 8234
mp 703 8229 8235
mp 753 8227 8236
mp 1247 8237 1164
subst 753 704 5 8225 8238
mp 749 1164 8239
intro 8240
gen 8241
mp 710 8218 8242
intro 8243
dne 8244
intro 8245
gen 8246
intro 8247
gen 8248
mp 8071 8098 8249
intro 8250
gen 8251
mp 799 8067 8252
intro 8253
* 51 51
+ 8255 1
= 8256 66
imp 8257 80
all 8258
imp 8259 80
= 588 8255
imp 8261 80
all 8262
imp 8263 80
= 8256 5
imp 8265 80
all 8266
imp 8267 80
imp 8268 753
imp 8264 8269
spec 1261 8255 1262
spec 8270 56 8271
= 51 8255
= 51 1
imp 8274 753
spec 101 51 1164
spec 8275 8255 8276
= 1 8255
spec 53 51 1164
refl 8255
law 8280
subst 8278 8255 51 8279 8281
mp 8273 8277 8282
mp 8264 8272 8283
= 8256 139
imp 8285 80
all 8286
imp 8287 80
imp 753 8288
imp 1118 8289
* 51 17
+ 8291 1
= 8292 3749
imp 8293 80
all 8294
imp 8295 80
imp 99 8296
imp 1247 8297
all 8298
= 8292 139
imp 8300 80
all 8301
imp 8302 80
imp 99 8303
imp 1118 8304
all 8305
all 8306
spec 148 51 1164
spec 8307 5 8308
spec 8299 51 8309
spec 8290 1 8310
mp 749 8311 1164
mp 753 8312 1164
mp 8260 8284 8313
intro 8314
intro 8315
gen 8316
gen 8317
mp 761 8254 8318
intro 8319
= 326 8108
imp 8321 80
all 8322
imp 8323 80
+ 8113 118
= 17 8325
imp 8326 80
all 8327
imp 8328 80
imp 8329 80
imp 8324 8330
imp 8331 80
imp 8332 80
imp 8105 8333
imp 8334 80
imp 8335 80
imp 230 8336
imp 8337 80
imp 8338 80
all 8339
imp 8340 80
imp 8341 80
all 8342
imp 8343 80
imp 8133 95
imp 8344 8345
all 8346
all 8347
imp 743 8348
all 8349
= 326 217
imp 8351 80
all 8352
imp 8353 80
+ 222 118
= 17 8355
imp 8356 80
all 8357
imp 8358 80
imp 8359 80
imp 8354 8360
imp 8361 80
imp 8362 80
imp 8077 8363
imp 8364 80
imp 8365 80
imp 230 8366
imp 8367 80
imp 8368 80
all 8369
imp 8370 80
imp 8371 80
all 8372
imp 8373 80
imp 8088 95
imp 8374 8375
all 8376
all 8377
ind 743
imp 539 367
all 8380
all 8381
imp 8382 572
imp 8383 80
imp 8384 80
imp 230 8385
imp 8386 80
imp 8387 80
all 8388
imp 8389 80
imp 8390 80
all 8391
imp 8392 80
imp 8393 584
spec 586 17 1164
spec 8394 1 8395
mp 8088 8396 1164
subst 3836 1 51 8397 3838
spec 8394 5 8395
mp 8374 8399 1164
subst 803 51 1 8398 8400
intro 8401
intro 8402
gen 8403
gen 8404
mp 8378 8379 8405
= 17 8168
imp 8407 80
imp 8167 8408
imp 8409 80
imp 8410 80
all 8411
= 160 1947
imp 8413 80
all 8414
imp 8415 80
imp 8416 321
all 8417
all 8418
s 617
* 8420 5
s 8421
= 372 8422
imp 8423 80
all 8424
imp 8425 80
* 1 8422
+ 8427 103
= 17 8428
imp 8429 80
all 8430
imp 8431 80
imp 8432 80
imp 8426 8433
imp 8434 80
imp 8435 80
imp 8419 8436
imp 8437 80
imp 8438 80
imp 230 8439
imp 8440 80
imp 8441 80
all 8442
imp 8443 80
imp 8444 80
all 8445
imp 8446 80
= 160 277
imp 8448 80
all 8449
imp 8450 80
imp 8451 271
all 8452
all 8453
* 980 5
s 8455
= 372 8456
imp 8457 80
all 8458
imp 8459 80
* 1 8456
+ 8461 103
= 17 8462
imp 8463 80
all 8464
imp 8465 80
imp 8466 80
imp 8460 8467
imp 8468 80
imp 8469 80
imp 8454 8470
imp 8471 80
imp 8472 80
imp 230 8473
imp 8474 80
imp 8475 80
all 8476
imp 8477 80
imp 8478 80
all 8479
imp 8480 80
imp 8481 8207
imp 8482 80
imp 8483 80
all 8484
imp 8485 80
imp 8447 8486
imp 621 271
all 8488
all 8489
imp 8490 658
imp 8491 80
imp 8492 80
imp 230 8493
imp 8494 80
imp 8495 80
all 8496
imp 8497 80
imp 8498 80
all 8499
imp 8500 80
imp 673 1284
all 8502
all 8503
imp 8504 692
imp 8505 80
imp 8506 80
imp 230 8507
imp 8508 80
imp 8509 80
all 8510
imp 8511 80
imp 8512 80
all 8513
imp 8514 80
* 1 540
= 5 8516
imp 8517 80
imp 8515 8518
imp 8519 80
imp 8520 80
all 8521
imp 8522 80
imp 8501 8523
all 8524
spec 714 103 1164
spec 8525 17 8526
spec 8487 5 8527
mp 8344 8528 1164
= 17 8205
imp 8530 80
imp 8481 8531
imp 8532 80
imp 8533 80
all 8534
= 326 8422
imp 8536 80
all 8537
imp 8538 80
+ 8427 118
= 17 8540
imp 8541 80
all 8542
imp 8543 80
imp 8544 80
imp 8539 8545
imp 8546 80
imp 8547 80
imp 8419 8548
imp 8549 80
imp 8550 80
imp 230 8551
imp 8552 80
imp 8553 80
all 8554
imp 8555 80
imp 8556 80
all 8557
imp 8558 80
= 160 278
imp 8560 80
all 8561
imp 8562 80
imp 8563 271
all 8564
all 8565
s 980
* 8567 5
s 8568
= 372 8569
imp 8570 80
all 8571
imp 8572 80
* 1 8569
+ 8574 103
= 17 8575
imp 8576 80
all 8577
imp 8578 80
imp 8579 80
imp 8573 8580
imp 8581 80
imp 8582 80
imp 8566 8583
imp 8584 80
imp 8585 80
imp 230 8586
imp 8587 80
imp 8588 80
all 8589
imp 8590 80
imp 8591 80
all 8592
imp 8593 80
= 160 251
imp 8595 80
all 8596
imp 8597 80
imp 8598 1284
all 8599
all 8600
* 1947 5
s 8602
= 372 8603
imp 8604 80
all 8605
imp 8606 80
* 1 8603
+ 8608 103
= 17 8609
imp 8610 80
all 8611
imp 8612 80
imp 8613 80
imp 8607 8614
imp 8615 80
imp 8616 80
imp 8601 8617
imp 8618 80
imp 8619 80
imp 230 8620
imp 8621 80
imp 8622 80
all 8623
imp 8624 80
imp 8625 80
all 8626
imp 8627 80
imp 8628 8518
imp 8629 80
imp 8630 80
all 8631
imp 8632 80
imp 8594 8633
imp 621 1284
all 8635
all 8636
imp 8637 658
imp 8638 80
imp 8639 80
imp 230 8640
imp 8641 80
imp 8642 80
all 8643
imp 8644 80
imp 8645 80
all 8646
imp 8647 80
imp 673 1335
all 8649
all 8650
imp 8651 692
imp 8652 80
imp 8653 80
imp 230 8654
imp 8655 80
imp 8656 80
all 8657
imp 8658 80
imp 8659 80
all 8660
imp 8661 80
* 1 622
= 5 8663
imp 8664 80
imp 8662 8665
imp 8666 80
imp 8667 80
all 8668
imp 8669 80
imp 8648 8670
all 8671
spec 714 118 1164
spec 8672 103 8673
spec 8634 5 8674
mp 8559 8675 1164
* 17 540
= 8677 1
mp 8530 1164 1164
intro 8679
intro 8680
mp 8532 1164 8681
intro 8682
dne 8683
subst 1113 17 8205 8684 1497
= 8677 8516
= 326 8456
imp 8687 80
all 8688
imp 8689 80
+ 8461 118
= 17 8691
imp 8692 80
all 8693
imp 8694 80
imp 8695 80
imp 8690 8696
imp 8697 80
imp 8698 80
imp 8454 8699
imp 8700 80
imp 8701 80
imp 230 8702
imp 8703 80
imp 8704 80
all 8705
imp 8706 80
imp 8707 80
all 8708
imp 8709 80
= 276 8603
imp 8711 80
all 8712
imp 8713 80
+ 8608 207
= 17 8715
imp 8716 80
all 8717
imp 8718 80
imp 8719 80
imp 8714 8720
imp 8721 80
imp 8722 80
imp 8601 8723
imp 8724 80
imp 8725 80
imp 230 8726
imp 8727 80
imp 8728 80
all 8729
imp 8730 80
imp 8731 80
all 8732
imp 8733 80
imp 8628 803
imp 8734 8735
imp 235 1335
all 8737
all 8738
imp 8739 339
imp 8740 80
imp 8741 80
imp 230 8742
imp 8743 80
imp 8744 80
all 8745
imp 8746 80
imp 8747 80
all 8748
imp 8749 80
imp 8739 385
imp 8751 80
imp 8752 80
imp 230 8753
imp 8754 80
imp 8755 80
all 8756
imp 8757 80
imp 8758 80
all 8759
imp 8760 80
imp 8761 95
imp 8750 8762
all 8763
spec 8764 5 1164
spec 8736 1 8765
= 103 1667
imp 8767 80
imp 8710 8768
mp 8710 1164 1164
intro 8770
intro 8771
mp 8769 1164 8772
intro 8773
dne 8774
mp 8710 8766 8775
mp 8481 1164 1164
intro 8777
intro 8778
mp 8532 1164 8779
intro 8780
dne 8781
mp 8481 8776 8782
refl 1667
law 8784
subst 8686 5 1 8783 8785
subst 8678 8205 17 8685 8786
mp 8767 1164 1164
intro 8788
intro 8789
mp 8769 1164 8790
intro 8791
dne 8792
subst 1553 1667 17 8787 8793
mp 1231 1164 8794
intro 8795
gen 8796
mp 8535 8676 8797
intro 8798
dne 8799
mp 37 1164 8800
intro 8801
gen 8802
mp 8412 8529 8803
intro 8804
dne 8805
intro 8806
intro 8807
gen 8808
gen 8809
intro 8810
gen 8811
mp 8350 8406 8812
gen 8813
mp 745 8320 8814
intro 8815
imp 8412 80
= 103 8205
imp 8818 80
imp 8481 8819
imp 8820 80
imp 8821 80
all 8822
imp 8823 80
* 275 17
s 8825
= 7 8826
imp 8827 80
all 8828
imp 8829 80
* 1 8826
+ 8831 5
= 103 8832
imp 8833 80
all 8834
imp 8835 80
imp 8836 80
imp 8830 8837
imp 8838 80
imp 8839 80
all 8840
= 207 243
imp 8842 80
all 8843
imp 8844 80
imp 8845 80
imp 241 8846
imp 8847 80
imp 8848 80
all 8849
imp 8850 80
all 8851
spec 615 5 1164
spec 8852 1 8853
spec 613 103 8854
= 118 8516
imp 8856 80
imp 8628 8857
imp 8858 80
imp 8859 80
all 8860
imp 8861 80
spec 8860 1 1164
= 118 223
imp 8864 80
all 8865
imp 8866 80
imp 8867 80
imp 221 8868
imp 8869 80
= 540 243
imp 8871 80
all 8872
imp 8873 80
imp 8874 80
imp 241 8875
imp 8876 80
= 540 313
imp 8878 80
all 8879
imp 8880 80
imp 8881 80
imp 312 8882
imp 8883 80
imp 8877 8884
imp 8137 8885
all 8886
all 8887
= 160 8142
imp 8889 80
all 8890
imp 8891 80
+ 8147 17
= 118 8893
imp 8894 80
all 8895
imp 8896 80
imp 8897 80
imp 8892 8898
imp 8899 80
imp 8900 80
imp 8888 8901
imp 8902 80
imp 8903 80
imp 8870 8904
imp 8905 80
imp 8906 80
all 8907
imp 8908 80
spec 8479 17 1164
s 8291
= 215 8911
imp 8912 80
all 8913
imp 8914 80
* 1 8911
+ 8916 51
= 103 8917
imp 8918 80
all 8919
imp 8920 80
imp 8921 80
imp 8915 8922
imp 8923 80
* 159 118
s 8925
= 7 8926
imp 8927 80
all 8928
imp 8929 80
* 1 8926
+ 8931 5
= 207 8932
imp 8933 80
all 8934
imp 8935 80
imp 8936 80
imp 8930 8937
imp 8938 80
* 255 118
s 8940
= 354 8941
imp 8942 80
all 8943
imp 8944 80
* 1 8941
+ 8946 352
= 207 8947
imp 8948 80
all 8949
imp 8950 80
imp 8951 80
imp 8945 8952
imp 8953 80
imp 8939 8954
imp 673 8955
all 8956
all 8957
imp 8958 8840
imp 8959 80
imp 8960 80
imp 8924 8961
imp 8962 80
spec 8907 5 1164
mp 8924 1164 1164
= 372 1947
imp 8966 80
all 8967
imp 8968 80
* 371 207
s 8970
= 7 8971
imp 8972 80
all 8973
imp 8974 80
* 1 8971
+ 8976 5
= 540 8977
imp 8978 80
all 8979
imp 8980 80
imp 8981 80
imp 8975 8982
imp 8983 80
s 371
* 8985 207
s 8986
= 308 8987
imp 8988 80
all 8989
imp 8990 80
* 1 8987
+ 8992 306
= 540 8993
imp 8994 80
all 8995
imp 8996 80
imp 8997 80
imp 8991 8998
imp 8999 80
imp 8984 9000
imp 8969 9001
* 159 540
s 9003
= 7 9004
imp 9005 80
all 9006
imp 9007 80
* 1 9004
+ 9009 5
= 622 9010
imp 9011 80
all 9012
imp 9013 80
imp 9014 80
imp 9008 9015
imp 9016 80
* 255 540
s 9018
= 254 9019
imp 9020 80
all 9021
imp 9022 80
* 1 9019
+ 9024 252
= 622 9025
imp 9026 80
all 9027
imp 9028 80
imp 9029 80
imp 9023 9030
imp 9031 80
imp 9017 9032
imp 8563 9033
all 9034
spec 9035 5 1164
spec 9002 1 9036
+ 622 1
= 9038 980
imp 9039 80
all 9040
imp 9041 80
= 372 351
imp 9043 80
all 9044
imp 9045 80
= 6408 5
imp 9047 80
all 9048
imp 9049 80
= 372 5
imp 9051 80
all 9052
imp 9053 80
imp 9050 9054
imp 9046 9055
= 326 17
imp 9057 80
all 9058
imp 9059 80
= 326 5
imp 9061 80
all 9062
imp 9063 80
imp 99 9064
imp 9060 9065
all 9066
spec 116 6 1164
spec 9067 540 9068
spec 9056 617 9069
mp 673 9070 1164
spec 93 540 1164
mp 9042 9071 9072
mp 8102 9037 9073
mp 8939 9074 1164
intro 9075
intro 9076
gen 9077
gen 9078
mp 8958 1164 9079
mp 8839 9080 1164
intro 9081
mp 8960 8965 9082
intro 9083
mp 8963 8964 9084
intro 9085
mp 8909 8910 9086
intro 9087
mp 8481 1164 9088
* 8106 17
s 9090
= 543 9091
imp 9092 80
all 9093
imp 9094 80
* 1 9091
+ 9096 541
= 103 9097
imp 9098 80
all 9099
imp 9100 80
imp 9101 80
imp 9095 9102
imp 9103 80
= 326 9091
imp 9105 80
all 9106
imp 9107 80
+ 9096 118
= 103 9109
imp 9110 80
all 9111
imp 9112 80
imp 9113 80
imp 9108 9114
imp 9115 80
* 8420 103
s 9117
= 276 9118
imp 9119 80
all 9120
imp 9121 80
* 1 9118
+ 9123 207
= 118 9124
imp 9125 80
all 9126
imp 9127 80
imp 9128 80
imp 9122 9129
imp 9130 80
= 7 9118
imp 9132 80
all 9133
imp 9134 80
+ 9123 5
= 118 9136
imp 9137 80
all 9138
imp 9139 80
imp 9140 80
imp 9135 9141
imp 9142 80
imp 9143 1553
imp 9131 9144
* 8567 118
s 9146
= 160 9147
imp 9148 80
all 9149
imp 9150 80
* 1 9147
+ 9152 17
= 207 9153
imp 9154 80
all 9155
imp 9156 80
imp 9157 80
imp 9151 9158
imp 9159 80
= 7 9147
imp 9161 80
all 9162
imp 9163 80
+ 9152 5
= 207 9165
imp 9166 80
all 9167
imp 9168 80
imp 9169 80
imp 9164 9170
imp 9171 80
imp 9172 95
imp 9160 9173
all 9174
= 160 8971
imp 9176 80
all 9177
imp 9178 80
+ 8976 17
= 540 9180
imp 9181 80
all 9182
imp 9183 80
imp 9184 80
imp 9179 9185
imp 9186 80
imp 8984 95
imp 9187 9188
all 9189
all 9190
= 622 509
imp 9192 80
all 9193
imp 9194 80
imp 9195 80
imp 507 9196
imp 9197 80
= 622 521
imp 9199 80
all 9200
imp 9201 80
imp 9202 80
imp 520 9203
imp 9204 80
imp 9205 95
imp 9198 9206
all 9207
all 9208
all 9209
spec 534 17 1164
spec 9210 5 9211
spec 9191 325 9212
spec 9175 103 9213
spec 9145 8205 9214
mp 9116 9215 1164
= 276 275
imp 9217 80
all 9218
imp 9219 80
= 1288 617
imp 9221 80
all 9222
imp 9223 80
* 617 103
s 9225
= 7 9226
imp 9227 80
all 9228
imp 9229 80
* 1 9226
+ 9231 5
= 118 9232
imp 9233 80
all 9234
imp 9235 80
imp 9236 80
imp 9230 9237
imp 9238 80
= 625 9118
imp 9240 80
all 9241
imp 9242 80
+ 9123 623
= 118 9244
imp 9245 80
all 9246
imp 9247 80
imp 9248 80
imp 9243 9249
imp 9250 80
imp 9239 9251
imp 9224 9252
imp 8102 8955
all 9254
spec 9255 118 1164
spec 9253 1 9256
spec 83 325 1164
mp 9220 9257 9258
mp 8839 9259 1164
mp 9104 9216 9260
mp 8818 9089 9261
intro 9262
mp 8821 8863 9263
intro 9264
mp 8862 1164 9265
intro 9266
gen 9267
mp 8841 8855 9268
intro 9269
dne 9270
intro 9271
mp 657 1164 1164
intro 9273
intro 9274
mp 659 1164 9275
intro 9276
dne 9277
mp 657 9272 9278
intro 9279
mp 641 1164 1164
intro 9281
intro 9282
mp 659 1164 9283
intro 9284
dne 9285
mp 641 9280 9286
intro 9287
mp 660 1164 1164
intro 9289
intro 9290
mp 662 1164 9291
intro 9292
dne 9293
mp 660 9288 9294
intro 9295
mp 230 1164 1164
intro 9297
intro 9298
mp 662 1164 9299
intro 9300
dne 9301
mp 230 9296 9302
intro 9303
mp 663 9304 1164
mp 8824 1164 9305
intro 9306
gen 9307
mp 665 1164 9308
intro 9309
dne 9310
mp 8817 1164 9311
intro 9312
gen 9313
mp 668 1164 9314
intro 9315
dne 9316
intro 9317
gen 9318
gen 9319
gen 9320
mp 715 8816 9321
intro 9322
imp 496 80
all 9324
* 503 1
+ 9326 5
= 9327 17
imp 9328 80
all 9329
imp 9330 80
imp 9331 80
imp 520 9332
imp 9333 80
imp 9334 80
all 9335
imp 9336 80
* 184 5
spec 604 9338 1164
spec 9337 17 9339
imp 528 80
all 9341
imp 9342 80
spec 9341 1 1164
= 9327 207
imp 9345 80
all 9346
imp 9347 80
imp 9348 80
imp 520 9349
imp 9350 80
imp 9351 528
* 159 207
s 9353
= 7 9354
imp 9355 80
all 9356
imp 9357 80
* 9354 1
+ 9359 5
= 9360 540
imp 9361 80
all 9362
imp 9363 80
imp 9364 80
imp 9358 9365
imp 9366 80
* 1 9354
+ 9368 5
= 540 9369
imp 9370 80
all 9371
imp 9372 80
imp 9373 80
imp 9358 9374
imp 9375 80
imp 9367 9376
all 9377
= 489 622
imp 9379 80
all 9380
imp 9381 80
imp 9382 80
imp 241 9383
imp 9384 80
= 622 243
imp 9386 80
all 9387
imp 9388 80
imp 9389 80
imp 241 9390
imp 9391 80
imp 9385 9392
all 9393
all 9394
spec 609 103 1164
spec 9395 17 9396
spec 9378 5 9397
spec 9352 1 9398
mp 496 9399 1164
mp 250 9344 9400
intro 9401
mp 9343 1164 9402
intro 9403
gen 9404
mp 9325 9340 9405
intro 9406
dne 9407
gen 9408
gen 9409
gen 9410
mp 616 9323 9411
intro 9412
mp 241 1164 1164
intro 9414
intro 9415
mp 495 1164 9416
intro 9417
dne 9418
mp 241 1164 9419
mp 493 1164 1164
intro 9421
intro 9422
mp 495 1164 9423
intro 9424
dne 9425
spec 511 1 1164
* 503 5
+ 9428 17
= 9429 42
= 9326 508
spec 63 237 1164
spec 9431 1 9432
refl 489
law 9434
subst 9430 488 242 9433 9435
= 1 9429
subst 9437 489 118 1164 9435
subst 6942 489 243 9436 9438
mp 244 9427 9439
intro 9440
mp 513 1164 9441
intro 9442
gen 9443
mp 492 9426 9444
intro 9445
dne 9446
mp 247 9420 9447
intro 9448
intro 9449
gen 9450
gen 9451
gen 9452
gen 9453
mp 610 9413 9454
intro 9455
= 474 159
imp 9457 80
all 9458
imp 9459 80
imp 9460 80
imp 473 9461
imp 9462 80
imp 9463 80
all 9464
imp 9465 80
imp 603 9466
all 9467
= 3937 0
imp 9469 80
all 9470
imp 9471 80
imp 9472 80
imp 3935 9473
imp 9474 80
imp 9475 80
all 9476
imp 9477 80
ind 603
+ 55 0
= 9480 0
imp 9481 80
all 9482
imp 9483 80
imp 9484 80
imp 592 9485
imp 9486 80
spec 9476 0 1164
spec 592 1 1164
mp 592 1164 9489
* 184 0
+ 9491 0
= 9492 0
spec 9482 0 1164
* 6 0
+ 9495 0
= 9496 1
mul0 184
law 9498
add0 9491
law 9500
subst 9497 9491 0 9499 9501
mp 9493 9494 9502
intro 9503
mp 9484 9490 9504
intro 9505
mp 9487 9488 9506
intro 9507
mp 9478 9479 9508
+ 445 5
= 9510 371
imp 9511 80
all 9512
imp 9513 80
imp 9514 80
imp 3952 9515
imp 9516 80
imp 9517 80
all 9518
imp 9519 80
mp 597 1164 1164
intro 9521
intro 9522
mp 599 1164 9523
intro 9524
dne 9525
* 275 1
+ 9527 5
= 9528 325
imp 9529 80
all 9530
imp 9531 80
imp 9532 80
imp 3968 9533
imp 9534 80
imp 9535 80
all 9536
imp 9537 80
= 6 371
imp 9539 80
+ 255 1
= 9541 325
imp 9542 80
all 9543
imp 9544 80
+ 445 159
= 9546 371
imp 9547 80
all 9548
imp 9549 80
imp 9550 80
imp 9545 9551
imp 9552 80
spec 9536 6 1164
= 160 325
imp 9555 80
all 9556
imp 9557 80
= 159 1
imp 9559 80
+ 8985 1
= 9561 5
imp 9562 80
all 9563
imp 9564 80
imp 9560 9565
imp 9054 9566
spec 201 6 1164
spec 9567 371 9568
mp 9558 9569 1164
mp 9540 9570 1164
mp 9545 1164 9571
+ 461 6
= 9573 159
spec 9548 1 1164
+ 442 159
= 9576 1
s 474
+ 442 17
s 9579
= 9580 184
refl 9578
law 9582
subst 9581 474 17 1164 9583
addS 461 5
law 9585
subst 9577 9578 159 9584 9586
mp 9574 9575 9587
intro 9588
mp 9550 9572 9589
intro 9590
mp 9553 9554 9591
intro 9592
mp 9538 1164 9593
intro 9594
= 588 325
imp 9596 80
all 9597
imp 9598 80
+ 445 0
= 9600 371
imp 9601 80
all 9602
imp 9603 80
imp 9604 80
imp 9599 9605
imp 9606 80
spec 9536 0 1164
spec 592 103 1164
mp 9599 1164 9609
* 371 184
+ 9611 0
= 9612 159
spec 9602 184 1164
* 325 6
+ 9615 0
= 9616 1
+ 461 371
+ 442 325
= 9619 1
+ 61 1
+ 61 159
= 9621 9622
= 1 325
= 1 159
refl 6
law 9626
subst 9625 6 371 1164 9627
refl 371
law 9629
subst 9624 371 6 9628 9630
+ 55 6
refl 9632
law 9633
subst 9623 6 371 9631 9634
subst 9620 9573 159 9587 9635
mulS 371 1
law 9637
add0 9611
law 9639
subst 9617 9611 9618 9638 9640
subst 9617 9618 159 9636 9641
mp 9613 9614 9642
intro 9643
mp 9604 9610 9644
intro 9645
mp 9607 9608 9646
intro 9647
mp 9538 1164 9648
intro 9649
mp 9540 9595 9650
intro 9651
dne 9652
mp 9538 1164 9653
intro 9654
gen 9655
mp 596 9526 9656
intro 9657
dne 9658
intro 9659
mp 473 1164 1164
intro 9661
intro 9662
mp 599 1164 9663
intro 9664
dne 9665
mp 473 9660 9666
mp 9520 1164 9667
intro 9668
gen 9669
mp 602 1164 9670
intro 9671
dne 9672
intro 9673
gen 9674
mp 9468 9509 9675
gen 9676
mp 605 9456 9677
intro 9678
gen 3870
mp 593 9679 9680
intro 9681
= 5 51
= 17 51
= 326 8911
imp 9685 80
all 9686
imp 9687 80
+ 8916 118
= 103 9689
imp 9690 80
all 9691
imp 9692 80
imp 9693 80
imp 9688 9694
imp 9695 80
= 7 8911
imp 9697 80
all 9698
imp 9699 80
+ 8916 5
= 103 9701
imp 9702 80
all 9703
imp 9704 80
imp 9705 80
imp 9700 9706
imp 9707 80
imp 9708 6539
imp 9696 9709
* 51 103
s 9711
= 160 9712
imp 9713 80
all 9714
imp 9715 80
* 1 9712
+ 9717 17
= 118 9718
imp 9719 80
all 9720
imp 9721 80
imp 9722 80
imp 9716 9723
imp 9724 80
= 7 9712
imp 9726 80
all 9727
imp 9728 80
+ 9717 5
= 118 9730
imp 9731 80
all 9732
imp 9733 80
imp 9734 80
imp 9729 9735
imp 9736 80
imp 9737 95
imp 9725 9738
all 9739
= 540 509
imp 9741 80
all 9742
imp 9743 80
imp 9744 80
imp 507 9745
imp 9746 80
= 540 521
imp 9748 80
all 9749
imp 9750 80
imp 9751 80
imp 520 9752
imp 9753 80
imp 9754 95
imp 9747 9755
all 9756
all 9757
all 9758
spec 534 5 1164
spec 9759 1 9760
spec 532 0 9761
spec 9740 17 9762
spec 9710 51 9763
mp 571 9764 1164
mp 230 9765 1164
intro 9766
mp 571 1164 1164
intro 9768
intro 9769
mp 573 1164 9770
intro 9771
dne 9772
mp 571 9767 9773
intro 9774
mp 559 1164 1164
intro 9776
intro 9777
mp 573 1164 9778
intro 9779
dne 9780
mp 559 9775 9781
intro 9782
mp 574 1164 1164
intro 9784
intro 9785
mp 576 1164 9786
intro 9787
dne 9788
mp 574 9783 9789
intro 9790
mp 576 1164 9299
intro 9792
dne 9793
mp 230 9791 9794
intro 9795
mp 577 9796 1164
mp 9684 1164 9797
intro 9798
gen 9799
mp 579 1164 9800
intro 9801
dne 9802
mp 9683 1164 9803
intro 9804
gen 9805
mp 582 1164 9806
intro 9807
dne 9808
intro 9809
gen 9810
gen 9811
mp 587 9682 9812
intro 9813
+ 9326 17
= 9815 207
imp 9816 80
all 9817
imp 9818 80
imp 9819 80
imp 507 9820
imp 9821 80
* 325 207
s 9823
= 372 9824
imp 9825 80
all 9826
imp 9827 80
* 9824 1
+ 9829 103
= 9830 540
imp 9831 80
all 9832
imp 9833 80
imp 9834 80
imp 9828 9835
imp 9836 80
= 7 9824
imp 9838 80
all 9839
imp 9840 80
+ 9829 5
= 9842 540
imp 9843 80
all 9844
imp 9845 80
imp 9846 80
imp 9841 9847
imp 9848 80
imp 9849 803
imp 9837 9850
* 275 540
s 9852
= 160 9853
imp 9854 80
all 9855
imp 9856 80
* 9853 1
+ 9858 17
= 9859 622
imp 9860 80
all 9861
imp 9862 80
imp 9863 80
imp 9857 9864
imp 9865 80
= 7 9853
imp 9867 80
all 9868
imp 9869 80
+ 9858 5
= 9871 622
imp 9872 80
all 9873
imp 9874 80
imp 9875 80
imp 9870 9876
imp 9877 80
imp 9878 95
imp 9866 9879
all 9880
= 462 351
imp 9882 80
all 9883
imp 9884 80
imp 9885 80
imp 460 9886
imp 9887 80
= 474 351
imp 9889 80
all 9890
imp 9891 80
imp 9892 80
imp 473 9893
imp 9894 80
imp 9895 95
imp 9888 9896
all 9897
all 9898
spec 486 118 1164
spec 9899 236 9900
spec 9881 5 9901
spec 9851 1 9902
* 1 9824
+ 9904 5
= 540 9905
imp 9906 80
all 9907
imp 9908 80
imp 9909 80
imp 9841 9910
imp 9911 80
imp 9912 9849
* 9004 1
+ 9914 5
= 9915 622
imp 9916 80
all 9917
imp 9918 80
imp 9919 80
imp 9008 9920
imp 9921 80
imp 9017 9922
all 9923
= 351 243
imp 9925 80
all 9926
imp 9927 80
imp 9928 80
imp 241 9929
imp 9930 80
= 489 351
imp 9932 80
all 9933
imp 9934 80
imp 9935 80
imp 241 9936
imp 9937 80
imp 9931 9938
all 9939
all 9940
spec 500 118 1164
spec 9941 103 9942
spec 9924 17 9943
spec 9913 5 9944
mp 516 9945 1164
mp 9822 9903 9946
spec 9913 1 9944
mp 528 9948 1164
mp 9351 9947 9949
intro 9950
intro 9951
gen 9952
gen 9953
gen 9954
gen 9955
gen 9956
mp 535 9814 9957
intro 9958
mp 249 1164 9416
intro 9960
dne 9961
mp 241 1164 9962
mp 247 1164 1164
intro 9964
intro 9965
mp 249 1164 9966
intro 9967
dne 9968
spec 9817 1 1164
= 9429 1
subst 3755 118 243 1164 6194
subst 9971 243 118 9972 9436
mp 490 9970 9973
intro 9974
mp 9819 1164 9975
intro 9976
gen 9977
mp 246 9969 9978
intro 9979
dne 9980
mp 493 9963 9981
intro 9982
intro 9983
gen 9984
gen 9985
gen 9986
gen 9987
mp 501 9959 9988
intro 9989
imp 447 80
all 9991
= 443 9579
= 3650 6190
= 118 103
imp 9994 9995
+ 1 207
= 9997 13
= 207 5
imp 9998 9999
all 10000
spec 46 103 1164
spec 10001 17 10002
spec 9996 442 10003
+ 8825 118
= 10005 1
+ 9527 103
+ 8825 103
= 10007 10008
imp 2061 80
all 10010
imp 10011 80
imp 10012 803
imp 112 10013
spec 205 5 1164
spec 10014 1 10015
= 372 275
imp 10017 80
all 10018
imp 10019 80
= 326 617
imp 10021 80
all 10022
imp 10023 80
+ 677 103
= 10025 540
+ 9527 118
= 10027 540
imp 10028 195
imp 10026 10029
imp 10024 10030
= 276 980
imp 10032 80
all 10033
imp 10034 80
+ 8141 118
= 10036 622
* 617 1
+ 10038 207
= 10039 622
imp 10040 195
imp 10037 10041
imp 10035 10042
all 10043
= 1288 1947
imp 10045 80
all 10046
imp 10047 80
+ 8455 207
= 10049 351
* 980 1
+ 10051 17
= 10052 351
imp 10053 195
imp 10050 10054
imp 10048 10055
all 10056
all 10057
= 326 278
imp 10059 80
all 10060
imp 10061 80
+ 8602 103
= 10063 277
* 1947 1
+ 10065 17
= 10066 277
imp 10067 195
imp 10064 10068
imp 10062 10069
all 10070
all 10071
all 10072
= 443 251
= 446 251
imp 10075 195
imp 10074 10076
imp 441 10077
all 10078
all 10079
all 10080
all 10081
spec 455 207 1164
spec 10082 118 10083
spec 10073 17 10084
spec 10058 103 10085
spec 10044 1 10086
spec 10031 5 10087
mp 10020 10088 1164
mp 447 10089 1164
mp 444 10090 1164
mp 99 10016 10091
= 276 617
imp 10093 80
all 10094
imp 10095 80
= 10005 540
= 10007 540
imp 10098 10012
imp 10097 10099
imp 10096 10100
= 1288 980
imp 10102 80
all 10103
imp 10104 80
+ 8141 207
= 10106 622
+ 10038 118
= 10108 622
imp 10109 195
imp 10107 10110
imp 10105 10111
all 10112
= 981 1947
imp 10114 80
all 10115
imp 10116 80
+ 8455 540
= 10118 351
imp 10119 10054
imp 10117 10120
all 10121
all 10122
spec 10073 103 10084
spec 10123 17 10124
spec 10113 5 10125
spec 10101 1 10126
mp 441 10127 1164
mp 444 10128 1164
mp 447 10129 1164
mp 195 10092 10130
subst 1137 5 1 10131 3829
subst 3836 1 5 10132 3838
refl 9579
law 10134
subst 10009 5 1 10133 10135
= 1 10025
refl 446
law 10138
subst 10137 446 207 1164 10139
subst 7135 446 9579 10136 10140
subst 10006 207 9579 10141 1164
mp 9993 10004 10142
mp 1231 1164 10143
intro 10144
gen 10145
mp 9992 1164 10146
intro 10147
dne 10148
mp 37 1164 10149
intro 10150
gen 10151
mp 465 1164 10152
intro 10153
dne 10154
intro 10155
mp 478 1164 1164
intro 10157
intro 10158
mp 480 1164 10159
intro 10160
dne 10161
mp 478 10156 10162
intro 10163
mp 480 1164 9663
intro 10165
dne 10166
mp 473 10164 10167
intro 10168
mp 481 10169 1164
intro 10170
mp 466 1164 1164
intro 10172
intro 10173
mp 468 1164 10174
intro 10175
dne 10176
mp 466 10171 10177
intro 10178
intro 3984
intro 10180
mp 468 1164 10181
intro 10182
dne 10183
mp 460 10179 10184
intro 10185
mp 469 10186 1164
intro 10187
intro 10188
gen 10189
gen 10190
gen 10191
gen 10192
mp 487 9990 10193
intro 10194
s 10005
+ 10196 1
= 10197 10005
imp 10198 80
all 10199
imp 10200 80
spec 172 443 1164
+ 10025 1
= 10203 10005
imp 10204 80
all 10205
imp 10206 80
= 10197 10025
imp 10208 80
all 10209
imp 10210 80
+ 9225 207
s 10212
+ 10213 1
* 617 17
+ 10215 118
= 10214 10216
imp 10217 80
all 10218
imp 10219 80
+ 10216 1
= 10221 5
imp 10222 80
all 10223
imp 10224 80
= 10214 5
imp 10226 80
all 10227
imp 10228 80
imp 10225 10229
imp 10220 10230
* 980 118
+ 10232 540
s 10233
+ 10234 1
= 10235 17
imp 10236 80
all 10237
imp 10238 80
= 10235 5
imp 10240 80
all 10241
imp 10242 80
imp 99 10243
imp 10239 10244
all 10245
s 443
spec 116 10247 1164
spec 10246 446 10248
spec 10231 443 10249
+ 8825 275
+ 10251 1
= 10252 10025
imp 10253 80
all 10254
imp 10255 80
= 10197 10251
imp 10257 80
all 10258
imp 10259 80
+ 9225 617
= 10214 10261
imp 10262 80
all 10263
imp 10264 80
+ 10261 1
= 10266 5
imp 10267 80
all 10268
imp 10269 80
imp 10270 10229
imp 10265 10271
spec 10246 9619 10248
spec 10272 446 10273
+ 8825 325
+ 10275 1
= 10276 10251
imp 10277 80
all 10278
imp 10279 80
= 10197 10275
imp 10281 80
all 10282
imp 10283 80
+ 9225 275
= 10214 10285
imp 10286 80
all 10287
imp 10288 80
+ 10285 1
= 10290 5
imp 10291 80
all 10292
imp 10293 80
imp 10294 10229
imp 10289 10295
+ 442 371
spec 10246 10297 10248
spec 10296 9619 10298
= 10247 10297
= 10196 1
imp 10301 10229
spec 101 10247 1164
spec 10302 10297 10303
= 1 10275
addS 442 103
law 10306
refl 10297
law 10308
subst 10305 10297 10247 10307 10309
mp 10300 10304 10310
mp 10284 10299 10311
+ 8825 1
= 10313 8825
imp 10314 80
all 10315
imp 10316 80
+ 9225 1
= 10318 9225
imp 10319 80
all 10320
imp 10321 80
= 276 5
imp 10323 80
all 10324
imp 10325 80
+ 9225 5
= 10290 10327
imp 10328 80
all 10329
imp 10330 80
imp 10326 10331
imp 10322 10332
+ 10232 1
= 10334 10232
imp 10335 80
all 10336
imp 10337 80
+ 10232 17
+ 10339 1
+ 10232 5
= 10340 10341
imp 10342 80
all 10343
imp 10344 80
imp 99 10345
imp 10338 10346
all 10347
* 1947 207
+ 10349 1
= 10350 103
imp 10351 80
all 10352
imp 10353 80
+ 10349 17
+ 10355 1
= 10356 126
imp 10357 80
all 10358
imp 10359 80
imp 99 10360
imp 10354 10361
all 10362
all 10363
spec 135 442 1164
spec 10364 442 10365
spec 10348 371 10366
spec 10333 325 10367
spec 83 442 1164
mp 10317 10368 10369
mp 441 10370 1164
mp 10280 10312 10371
mp 10260 10274 10372
+ 677 1
= 10374 10025
imp 10375 80
all 10376
imp 10377 80
= 10252 677
imp 10379 80
all 10380
imp 10381 80
= 10266 10215
imp 10383 80
all 10384
imp 10385 80
+ 10215 1
= 10387 5
imp 10388 80
all 10389
imp 10390 80
imp 10391 10270
imp 10386 10392
+ 10232 980
+ 10394 1
= 10395 17
imp 10396 80
all 10397
imp 10398 80
= 10395 5
imp 10400 80
all 10401
imp 10402 80
imp 99 10403
imp 10399 10404
all 10405
spec 116 9619 1164
spec 10406 445 10407
spec 10393 446 10408
* 275 159
+ 10410 1
= 10411 677
imp 10412 80
all 10413
imp 10414 80
= 10252 10410
imp 10416 80
all 10417
imp 10418 80
* 617 371
= 10266 10420
imp 10421 80
all 10422
imp 10423 80
+ 10420 1
= 10425 5
imp 10426 80
all 10427
imp 10428 80
imp 10429 10270
imp 10424 10430
spec 10406 9615 10407
spec 10431 445 10432
= 9619 9615
= 10251 1
imp 10435 10270
spec 101 9619 1164
spec 10436 9615 10437
= 1 10410
mulS 325 5
law 10440
refl 9615
law 10442
subst 10439 9615 9619 10441 10443
mp 10434 10438 10444
mp 10419 10433 10445
= 10425 8141
imp 10447 80
all 10448
imp 10449 80
imp 9054 10450
imp 9224 10451
= 981 980
imp 10453 80
all 10454
imp 10455 80
* 980 17
+ 10457 1
= 10458 8455
imp 10459 80
all 10460
imp 10461 80
imp 99 10462
imp 10456 10463
all 10464
= 1948 103
imp 10466 80
all 10467
imp 10468 80
* 1947 17
+ 10470 1
= 10471 139
imp 10472 80
all 10473
imp 10474 80
imp 99 10475
imp 10469 10476
all 10477
all 10478
spec 148 325 1164
spec 10479 325 10480
spec 10465 6 10481
spec 10452 1 10482
mp 9220 10483 9258
mp 177 10484 1164
mp 10415 10446 10485
mp 10382 10409 10486
= 446 446
spec 10376 17 1164
mp 10488 10489 10139
intro 10490
mp 10378 10487 10491
mp 10256 10373 10492
mp 10211 10250 10493
= 446 443
= 10025 1
imp 10496 10225
spec 101 446 1164
spec 10497 443 10498
= 1 10005
refl 443
law 10501
subst 10500 443 207 1164 10502
subst 10496 207 443 10503 1164
mp 10495 10499 10504
mp 10207 10494 10505
mp 10201 10202 10506
intro 10507
imp 195 80
spec 436 1 1164
spec 435 5 10510
mp 10509 10511 1164
mp 177 10508 10512
intro 10513
dne 10514
intro 10515
intro 10516
intro 10517
gen 10518
gen 10519
gen 10520
gen 10521
gen 10522
gen 10523
mp 456 10195 10524
intro 10525
imp 3836 80
spec 201 1 1164
spec 200 5 10528
imp 112 80
imp 10530 10012
spec 197 5 1164
spec 10531 1 10532
mp 191 10533 1164
mp 195 10529 10534
imp 803 112
spec 101 5 1164
spec 10536 1 10537
subst 3836 1 5 1164 3838
mp 95 10538 10539
mp 99 1164 10540
intro 10541
mp 10527 10535 10542
intro 10543
gen 10544
gen 10545
mp 437 10526 10546
intro 10547
imp 7506 80
imp 7668 10549
imp 1851 10550
imp 1315 10551
imp 211 10552
imp 209 10553
imp 1852 10554
imp 7698 80
imp 7697 10556
imp 7686 10557
imp 1552 10558
imp 209 10559
imp 1852 10560
imp 1854 10561
all 10562
imp 7752 398
imp 7741 10564
imp 7730 10565
imp 1852 10566
imp 1854 10567
imp 1946 10568
all 10569
all 10570
imp 7836 398
imp 7809 10572
imp 7785 10573
imp 213 10574
imp 1946 10575
imp 2089 10576
all 10577
all 10578
all 10579
imp 7928 398
imp 7901 10581
imp 7874 10582
imp 213 10583
imp 211 10584
imp 824 10585
all 10586
all 10587
all 10588
all 10589
imp 8025 398
imp 7998 10591
imp 7971 10592
imp 213 10593
imp 211 10594
imp 209 10595
all 10596
all 10597
all 10598
all 10599
all 10600
spec 10601 207 1164
spec 10590 118 10602
spec 10580 103 10603
spec 10571 17 10604
spec 10563 5 10605
spec 10555 1 10606
mp 209 10607 1164
mp 211 10608 1164
mp 213 10609 1164
mp 305 10610 1164
mp 350 10611 1164
mp 396 10612 1164
mp 397 10613 1164
intro 10614
dne 10615
intro 10616
intro 10617
intro 10618
intro 10619
intro 10620
intro 10621
intro 10622
gen 10623
gen 10624
gen 10625
gen 10626
gen 10627
gen 10628
intro 10629
gen 10630
mp 430 10548 10631
intro 10632
= 160 17
imp 10634 80
all 10635
imp 10636 80
spec 172 5 1164
= 372 17
imp 10639 80
all 10640
imp 10641 80
imp 99 9054
imp 10642 10643
spec 9067 1 9068
spec 10644 5 10645
imp 803 80
imp 10647 9054
imp 112 10648
spec 201 5 1164
spec 10649 1 10650
mp 99 10651 1164
mp 178 10652 1164
mp 177 10646 10653
mp 195 10654 1164
mp 10637 10638 10655
intro 10656
dne 10657
intro 10658
intro 10659
gen 10660
gen 10661
mp 206 10633 10662
intro 10663
mp 183 4033 1164
= 326 103
imp 10666 80
all 10667
imp 10668 80
spec 10667 1 1164
+ 325 5
= 10671 1
= 1 124
refl 126
law 10674
subst 10673 126 17 1164 10675
subst 1113 17 126 10676 1497
= 10671 119
+ 51 6190
+ 103 184
+ 118 6
= 1 10681
= 10681 1
+ 103 588
+ 51 5
+ 118 10685
= 10686 1
+ 51 104
+ 51 7466
= 10689 588
spec 3651 1 3652
refl 10688
law 10692
subst 10690 104 6190 10691 10693
+ 118 588
+ 51 119
= 10695 10696
+ 207 8
+ 5 1252
= 10698 10699
all 10700
spec 34 103 1164
spec 10701 51 10702
spec 10697 1 10703
subst 10687 10688 10679 10694 10704
= 10681 119
= 6 1
+ 1 51
spec 15 1 1164
spec 14 51 10709
+ 5 51
= 1 10711
= 10711 1
s 3660
s 1794
= 10715 184
add0 1
law 10717
refl 10714
law 10719
subst 10716 3660 1 10718 10720
addS 1 0
law 10722
subst 10713 10714 184 10721 10723
refl 10708
law 10725
subst 10712 10708 184 10724 10726
subst 10707 10708 588 10710 10727
refl 10680
law 10729
subst 10706 184 588 10728 10730
subst 10683 10684 10679 10705 10731
subst 10682 10680 10679 10732 10730
+ 51 103
+ 10734 1
+ 51 118
+ 10736 5
= 10737 1
+ 10736 1
= 10739 10696
+ 10685 1
+ 51 8
= 10741 10742
all 10743
spec 23 51 1164
spec 10744 103 10745
spec 10740 1 10746
subst 10738 10688 10679 10694 10747
= 10671 13
= 325 1
+ 103 51
spec 3651 51 3652
+ 118 51
= 1 10753
= 10753 1
s 1815
s 1901
= 10757 184
refl 10756
law 10759
subst 10758 1815 103 3601 10760
addS 103 0
law 10762
subst 10755 10756 371 10761 10763
refl 10751
law 10765
subst 10754 10751 371 10764 10766
subst 10750 10751 10734 10752 10767
refl 372
law 10769
subst 10749 371 10734 10768 10770
subst 10672 10735 10679 10748 10771
subst 10672 10679 10680 10733 10772
subst 10678 184 5 3931 10773
subst 10672 126 17 10677 10774
mp 10639 10670 10775
intro 10776
mp 10669 1164 10777
intro 10778
gen 10779
mp 187 10665 10780
intro 10781
dne 10782
mp 10642 1164 10783
intro 10784
subst 7295 0 1 3839 7299
subst 6539 25 5 1164 10786
mp 37 1164 10787
intro 10788
dne 10789
mp 10642 1164 10790
intro 10791
mp 183 10785 10792
intro 10793
dne 10794
mp 10642 1164 10795
intro 10796
gen 10797
mp 98 1164 10798
intro 10799
dne 10800
intro 10801
intro 10802
gen 10803
gen 10804
mp 202 10664 10805
intro 10806
imp 177 80
= 8 159
imp 10809 80
all 10810
imp 10811 80
imp 10808 10812
all 10813
imp 197 10814
all 10815
imp 88 80
= 8 0
imp 10818 80
all 10819
imp 10820 80
imp 10817 10821
all 10822
ind 197
mp 88 1164 3707
intro 10825
dne 10826
intro 10827
gen 10828
mp 10823 10824 10829
= 25 371
imp 10831 80
all 10832
imp 10833 80
= 8 325
imp 10835 80
all 10836
imp 10837 80
spec 166 1 1164
spec 165 17 10839
imp 7392 80
imp 2220 80
all 10842
imp 10843 80
imp 10841 10844
spec 10845 1 1164
= 326 6
imp 10847 80
all 10848
imp 10849 80
imp 7392 10850
spec 166 17 1164
spec 10851 1 10852
mp 112 10853 1164
subst 9064 184 5 3931 10854
mp 10642 1164 10855
intro 10856
mp 10530 10846 10857
mp 10012 10840 10858
subst 10838 184 5 3931 10859
mp 10834 1164 10860
intro 10861
gen 10862
mp 187 10665 10863
intro 10864
dne 10865
mp 10812 1164 10866
intro 10867
= 8 371
imp 10869 80
all 10870
imp 10871 80
spec 88 6 1164
subst 10872 0 1 3839 10873
mp 10812 1164 10874
intro 10875
mp 183 10868 10876
intro 10877
dne 10878
intro 10879
gen 10880
intro 10881
gen 10882
mp 10816 10830 10883
mp 198 10807 10884
intro 10885
= 184 0
imp 10887 80
= 6 184
imp 10889 80
all 10890
imp 10891 80
imp 10888 10892
imp 189 10893
all 10894
imp 1798 80
= 0 184
imp 10897 80
all 10898
imp 10899 80
imp 10896 10900
ind 189
mp 1798 1164 1419
intro 10903
dne 10904
intro 10905
mp 10901 10902 10906
= 184 184
spec 10890 1 1164
refl 184
law 10910
mp 10908 10909 10911
intro 10912
intro 10913
intro 10914
gen 10915
mp 10895 10907 10916
mp 190 10886 10917
intro 10918
mp 177 10646 1164
spec 101 1 1164
spec 100 5 10921
subst 1137 5 1 1164 3829
mp 3836 10922 10923
mp 195 10920 10924
mp 10637 10638 10925
intro 10926
intro 10927
gen 10928
gen 10929
mp 181 10919 10930
intro 10931
nz 1
law 10933
+ 5 184
= 10935 1794
+ 1 6
= 10937 3660
= 6 0
imp 10938 10939
+ 1 159
= 10941 13
= 159 5
imp 10942 10943
all 10944
spec 46 184 1164
spec 10945 0 10946
spec 10940 5 10947
+ 17 6
= 10949 1
+ 159 5
= 10951 1
= 1 1806
refl 1794
law 10954
subst 10953 1794 5 3624 10955
subst 10952 5 1794 10956 1164
+ 51 13
= 1 10951
+ 51 17
+ 10960 5
= 10961 1
+ 51 18
= 10963 588
= 25 42
spec 15 5 1164
spec 10965 1 10966
refl 10742
law 10968
subst 10964 8 13 10967 10969
+ 10960 1
+ 51 25
= 10971 10972
spec 10744 5 10745
spec 10973 1 10974
subst 10962 10742 10958 10970 10975
= 10951 13
spec 10965 51 10966
+ 17 51
= 1 10979
= 10979 1
s 1806
= 10982 184
refl 10715
law 10984
subst 10983 1794 5 3624 10985
addS 5 0
law 10987
subst 10981 10715 6 10986 10988
refl 10711
law 10990
subst 10980 10711 6 10989 10991
subst 9559 10711 10685 10978 10992
refl 7
law 10994
subst 10977 6 10685 10993 10995
subst 10952 10741 10958 10976 10996
subst 10959 7 10958 10997 10995
+ 5 588
+ 17 10685
= 11000 1
+ 17 588
= 11002 10972
+ 103 8
+ 5 104
= 11004 11005
all 11006
spec 34 5 1164
spec 11007 51 11008
spec 11003 1 11009
subst 11001 10742 10958 10970 11010
= 10949 25
refl 10935
law 11013
subst 11012 184 588 10728 11014
subst 10950 10999 10958 11011 11015
subst 10950 10958 7 10998 11016
subst 10950 7 1794 10957 11017
mp 10936 10948 11018
mp 10887 10934 11019
mp 80 1164 11020
intro 11021
gen 11022
mp 170 1164 11023
intro 11024
dne 11025
intro 11026
gen 11027
mp 173 10932 11028
intro 11029
= 372 159
imp 11031 80
all 11032
imp 11033 80
spec 11032 1 1164
+ 371 5
= 11036 184
= 1 126
refl 25
law 11039
subst 11038 25 5 1164 11040
subst 1137 5 25 11041 3829
= 11036 1
+ 51 42
s 25
s 126
= 1 11046
= 11046 1
+ 42 51
+ 5 103
+ 11050 51
= 11051 1
+ 1 10960
= 10999 10742
spec 34 1 1164
spec 33 51 11055
spec 11054 17 11056
+ 1 10979
+ 5 10751
= 11059 8
= 104 6190
spec 15 17 1164
spec 11061 51 11062
refl 11058
law 11064
subst 11060 10979 10960 11063 11065
+ 11050 1
= 11067 11005
spec 23 1 1164
spec 22 17 11069
spec 11068 51 11070
subst 11052 11058 11053 11066 11071
subst 11052 11053 11044 11057 11072
s 42
= 1 11051
+ 42 0
s 11076
+ 11050 0
s 11078
= 11079 184
add0 42
law 11081
refl 11077
law 11083
subst 11080 11076 42 11082 11084
addS 42 0
law 11086
subst 11052 11077 11074 11085 11087
refl 11049
law 11089
subst 11075 11049 11074 11088 11090
= 11046 184
spec 11061 1 11062
refl 11045
law 11094
subst 11092 25 42 11093 11095
subst 11048 11074 11049 11091 11096
subst 11048 11049 11044 11073 11097
subst 11047 11045 11044 11098 11095
+ 10734 5
= 11100 1
+ 51 126
= 11102 588
refl 10972
law 11104
subst 11103 25 42 11093 11105
= 10735 10688
spec 10744 17 10745
spec 11107 1 11108
subst 11101 10972 11044 11106 11109
= 11036 13
= 371 1
= 1 10751
= 10751 1
= 10756 184
refl 10982
law 11116
subst 11115 1806 17 3613 11117
addS 17 0
law 11119
subst 11114 10982 159 11118 11120
refl 10979
law 11122
subst 11113 10979 159 11121 11123
subst 11112 10979 10960 11063 11124
refl 160
law 11126
subst 11111 159 10960 11125 11127
subst 11043 10971 11044 11110 11128
subst 11043 11044 11045 11099 11129
subst 11037 25 5 11042 11130
mp 161 11035 11131
intro 11132
mp 11034 1164 11133
intro 11134
gen 11135
mp 98 1164 11136
intro 11137
dne 11138
intro 11139
gen 11140
gen 11141
mp 167 11030 11142
intro 11143
spec 121 1 1164
+ 104 5
= 11146 18
= 7467 104
= 7466 103
imp 11148 11149
+ 2209 1
= 11151 8
= 2209 5
imp 11152 11153
all 11154
spec 40 104 1164
spec 11155 17 11156
spec 11150 5 11157
+ 7466 17
= 11159 1
+ 1 11050
= 1 1034
= 1034 1
+ 17 118
+ 11164 5
= 11165 1
+ 5 6190
spec 11007 1 11008
spec 32 103 11168
+ 17 7466
= 11170 25
refl 11005
law 11172
subst 11171 104 6190 10691 11173
+ 11164 1
+ 17 119
= 11175 11176
= 150 11004
all 11178
spec 23 5 1164
spec 11179 103 11180
spec 11177 1 11181
subst 11166 11005 11167 11174 11182
subst 11166 11167 11161 11169 11183
= 1034 13
spec 3651 5 3652
refl 150
law 11187
subst 11185 126 11050 11186 11188
subst 11163 11067 11161 11184 11189
subst 11162 150 11161 11190 11188
+ 6190 5
+ 5 118
+ 11193 17
= 11194 1
+ 1 126
+ 5 124
= 11197 8
refl 11196
law 11199
subst 11198 126 11050 11186 11200
+ 11193 1
+ 5 119
= 11202 11203
spec 22 103 11069
spec 11204 5 11205
subst 11195 11196 11161 11201 11206
= 11159 42
refl 11146
law 11209
subst 11208 104 6190 10691 11210
subst 11160 11192 11161 11207 11211
subst 11160 11161 150 11191 11212
subst 11160 150 18 1164 11213
mp 11147 11158 11214
mp 105 11145 11215
intro 11216
mp 123 1164 11217
intro 11218
gen 11219
mp 153 1164 11220
intro 11221
dne 11222
intro 11223
gen 11224
gen 11225
gen 11226
mp 158 11144 11227
intro 11228
* 207 103
+ 11230 1
= 11231 137
imp 11232 80
all 11233
imp 11234 80
* 540 118
+ 11236 1
= 11237 11230
imp 11238 80
all 11239
imp 11240 80
* 5 103
+ 11242 3722
+ 11230 11243
= 11244 137
spec 11239 11243 1164
* 17 118
+ 11247 61
+ 11236 11248
= 11249 704
= 1 4261
refl 1436
law 11252
subst 11251 1436 118 1164 11253
subst 3755 118 1436 11254 6194
* 4261 5
+ 11247 11256
+ 11236 11257
* 4261 1
= 11258 11259
= 1 7466
refl 104
law 11262
subst 11261 104 17 1164 11263
subst 1113 17 104 11264 1497
= 11258 1
* 103 207
+ 11242 11267
+ 8205 11268
+ 61 11269
* 1436 104
* 4261 7466
= 1 11272
= 11272 1
+ 5 207
* 11275 6190
+ 17 540
* 11277 11193
= 11278 1
+ 61 11242
+ 8205 11267
+ 11280 11281
* 5 17
+ 11283 11247
* 118 540
+ 541 11285
+ 11284 11286
= 11287 1
+ 11242 11281
+ 61 11289
+ 11247 11286
+ 11283 11291
+ 11283 1
= 11292 11293
+ 541 1
+ 11247 11295
+ 11247 1
+ 541 11297
= 11296 11298
+ 11267 8
+ 11267 1
+ 5 11301
= 11300 11302
all 11303
spec 34 11242 1164
spec 11304 8205 11305
spec 11299 11267 11306
refl 11290
law 11308
subst 11294 11289 11269 11307 11309
+ 11284 1
+ 11283 11297
= 11311 11312
* 17 103
+ 11314 5
+ 11315 1
+ 11314 8
= 11316 11317
all 11318
spec 23 61 1164
spec 11319 11242 11320
spec 11313 11281 11321
subst 11288 11290 11270 11310 11322
* 5 6190
* 207 6190
+ 11324 11325
* 17 11193
* 540 11193
+ 11327 11328
= 11329 1
+ 11280 11325
+ 11284 11328
= 11332 11311
= 11328 1
+ 3757 11230
* 540 5
+ 11336 11236
= 11337 1
+ 8205 11230
+ 541 11236
= 11340 11295
* 540 1
= 11342 8516
spec 63 207 1164
spec 11343 103 11344
refl 11339
law 11346
subst 11341 11230 11267 11345 11347
+ 1 11236
= 11337 11349
spec 11343 1 11344
refl 11335
law 11352
subst 11350 3757 8205 11351 11353
subst 11338 11339 11281 11348 11354
* 540 8
+ 11336 11342
= 11356 11357
* 622 8
* 622 1
+ 7147 11360
= 11359 11361
all 11362
spec 71 207 1164
spec 11363 1 11364
spec 11358 103 11365
subst 11334 11335 11281 11355 11366
refl 11331
law 11368
subst 11333 11325 11281 11367 11369
+ 1 11328
= 11329 11371
= 11327 1
+ 56 11242
+ 66 11247
+ 1 11247
= 11375 11376
* 1 17
= 67 11378
spec 63 5 1164
spec 11379 1 11380
refl 11374
law 11382
subst 11377 56 61 11381 11383
* 103 8
+ 139 1119
= 11385 11386
all 11387
spec 71 5 1164
spec 11388 1 11389
spec 69 103 11390
subst 11373 11374 11280 11384 11391
refl 11326
law 11393
subst 11372 11324 11280 11392 11394
subst 11330 11331 11282 11370 11395
* 11277 1
+ 67 11342
= 11397 11398
* 126 1
+ 1119 56
= 11400 11401
all 11402
spec 77 5 1164
spec 11403 207 11404
spec 11399 6190 11405
subst 11279 11326 11282 11396 11406
subst 11279 11282 11270 11323 11407
* 11275 104
* 11277 7466
= 11410 11397
refl 11409
law 11412
subst 11411 104 6190 10691 11413
* 1 7466
= 11272 11415
+ 1 540
= 1454 11417
spec 15 207 1164
spec 11418 5 11419
refl 11271
law 11421
subst 11416 1436 11275 11420 11422
subst 11274 11409 11276 11414 11423
subst 11274 11276 11270 11408 11424
subst 11273 11271 11270 11425 11422
+ 8205 11242
+ 61 11427
+ 11267 11428
+ 541 11247
+ 11283 11430
+ 11285 11431
= 11432 1
+ 11267 11427
+ 61 11434
+ 11285 11430
+ 11283 11436
= 11437 11293
= 11436 1
+ 11267 11242
+ 8205 11440
+ 11285 11247
+ 541 11442
= 11443 11295
+ 11285 1
+ 1 11285
= 11445 11446
spec 15 11267 1164
spec 11447 11242 11448
refl 11441
law 11450
subst 11444 11440 11268 11449 11451
+ 11285 11295
+ 541 11445
= 11453 11454
* 207 622
+ 11456 8
+ 11456 1
+ 5 11458
= 11457 11459
all 11460
spec 34 11267 1164
spec 11461 8205 11462
spec 11455 11242 11463
subst 11439 11441 11269 11452 11464
refl 11435
law 11466
subst 11438 11434 11269 11465 11467
+ 11285 11293
+ 11283 11445
= 11469 11470
spec 11461 61 11462
spec 11471 11427 11472
subst 11433 11435 11270 11468 11473
* 1436 1
+ 11242 11475
+ 11267 11476
+ 11285 11257
= 11478 11445
= 11257 1
+ 61 8205
+ 11242 11481
+ 11283 541
+ 11247 11483
= 11484 1
+ 11242 8205
+ 61 11486
+ 11247 541
+ 11283 11488
= 11489 11293
= 11297 11376
spec 15 11242 1164
spec 11491 8205 11492
refl 11487
law 11494
subst 11490 11486 11427 11493 11495
+ 11247 11293
= 11497 11312
spec 11304 61 11305
spec 11498 8205 11499
subst 11485 11487 11428 11496 11500
= 11257 11297
= 11256 1
* 11275 1
* 11277 5
= 11505 1
+ 56 3757
+ 66 11336
= 11508 1
+ 61 3757
+ 11283 11336
= 11511 11293
refl 11510
law 11513
subst 11512 3757 8205 11351 11514
+ 1 11336
= 11508 11516
refl 11507
law 11518
subst 11517 56 61 11381 11519
subst 11509 11510 11481 11515 11520
spec 11399 1 11405
subst 11506 11507 11481 11521 11522
= 11256 61
refl 11475
law 11525
subst 11524 1436 11275 11420 11526
subst 11503 11504 11481 11523 11527
refl 11476
law 11529
subst 11502 11475 11481 11528 11530
subst 11480 11482 11428 11501 11531
refl 11477
law 11533
subst 11479 11476 11428 11532 11534
+ 1 11257
= 11258 11536
+ 11230 11476
refl 11538
law 11539
subst 11537 11230 11267 11345 11540
subst 11266 11477 11429 11535 11541
subst 11266 11429 11270 11474 11542
subst 11266 11270 11271 11426 11543
subst 11260 104 17 11265 11544
subst 11250 1436 118 11255 11545
mp 11245 11246 11546
intro 11547
mp 11241 1164 11548
intro 11549
gen 11550
mp 107 1164 11551
intro 11552
dne 11553
mp 11235 1164 11554
intro 11555
gen 11556
mp 122 1164 11557
intro 11558
dne 11559
intro 11560
intro 11561
gen 11562
gen 11563
gen 11564
gen 11565
mp 149 11229 11566
intro 11567
= 1033 124
imp 11569 80
all 11570
imp 11571 80
= 4086 1032
imp 11573 80
all 11574
imp 11575 80
+ 1032 8
= 11577 124
spec 11574 8 1164
+ 4085 18
= 11580 6190
+ 4261 1
= 11580 11582
= 11580 1
+ 103 207
+ 5 11585
+ 1 11586
+ 1436 104
+ 4261 7466
= 1 11589
= 11589 1
+ 11275 6190
+ 11277 11193
= 11593 1
+ 1 11585
+ 5 11595
spec 32 11585 11168
+ 207 6190
+ 5 11598
+ 540 11193
+ 17 11600
= 11601 25
= 11600 1
+ 1 1032
+ 5 4085
= 11605 8
spec 11418 103 11419
refl 11604
law 11608
subst 11606 1032 11585 11607 11609
+ 540 8
+ 5 1454
= 11611 11612
+ 622 8
+ 5 9038
= 11614 11615
all 11616
spec 34 207 1164
spec 11617 1 11618
spec 11613 103 11619
subst 11603 11604 11595 11610 11620
refl 11599
law 11622
subst 11602 11598 11595 11621 11623
+ 11277 1
+ 17 1454
= 11625 11626
spec 11179 207 11180
spec 11627 6190 11628
subst 11594 11599 11596 11624 11629
subst 11594 11596 11587 11597 11630
+ 11275 104
+ 11277 7466
= 11633 11625
refl 11632
law 11635
subst 11634 104 6190 10691 11636
+ 1 7466
= 11589 11638
refl 11588
law 11640
subst 11639 1436 11275 11420 11641
subst 11591 11632 11592 11637 11642
subst 11591 11592 11587 11631 11643
subst 11590 11588 11587 11644 11641
+ 11585 13
+ 118 540
+ 5 17
+ 11647 11648
= 11649 1
+ 1 11275
+ 103 11651
+ 5 11277
+ 118 11653
= 11654 1
+ 103 11275
+ 1 11656
+ 118 11277
+ 5 11658
= 11659 8
+ 118 25
= 11661 11176
spec 10701 5 10702
spec 11662 207 11663
refl 11657
law 11665
subst 11660 11656 11586 11664 11666
+ 118 8
= 11668 11203
spec 10701 1 10702
spec 11669 11275 11670
subst 11655 11657 11587 11667 11671
+ 207 13
+ 103 11673
+ 540 11648
+ 118 11675
= 11676 119
= 11675 1
+ 1 1436
+ 5 4261
= 11680 8
refl 11679
law 11682
subst 11681 1436 11275 11420 11683
spec 11613 5 11619
subst 11678 11679 11651 11684 11685
refl 11674
law 11687
subst 11677 11673 11651 11686 11688
+ 11647 1
+ 118 1454
= 11690 11691
= 1437 10698
all 11693
spec 23 103 1164
spec 11694 207 11695
spec 11692 13 11696
subst 11650 11674 11652 11689 11697
subst 11650 11652 11587 11672 11698
+ 11585 8
+ 11647 18
= 11701 11690
refl 11700
law 11703
subst 11702 8 13 10967 11704
+ 1 18
= 11580 11706
refl 11577
law 11708
subst 11707 1032 11585 11607 11709
subst 11584 11700 11646 11705 11710
subst 11584 11646 11587 11699 11711
subst 11584 11587 11588 11645 11712
subst 11583 104 17 11265 11713
subst 11581 1436 118 11255 11714
mp 11578 11579 11715
intro 11716
mp 11576 1164 11717
intro 11718
gen 11719
mp 107 1164 11720
intro 11721
dne 11722
mp 11572 1164 11723
intro 11724
gen 11725
mp 122 1164 11726
intro 11727
dne 11728
intro 11729
intro 11730
gen 11731
gen 11732
gen 11733
gen 11734
mp 136 11568 11735
intro 11736
= 119 17
imp 11738 80
all 11739
imp 11740 80
= 1252 103
imp 11742 80
all 11743
imp 11744 80
= 11668 17
spec 11743 8 1164
+ 207 18
= 11748 1
= 11748 13
= 1 2209
refl 7466
law 11752
subst 11751 7466 103 1164 11753
subst 1489 103 7466 11754 1491
+ 1 11193
+ 2209 5
= 1 11757
= 11757 1
+ 17 207
+ 11760 5
= 11761 1
+ 5 3650
spec 32 118 11168
+ 17 1436
= 11765 25
= 1252 9997
spec 15 118 1164
spec 11767 1 11768
refl 11203
law 11770
subst 11766 119 3650 11769 11771
+ 11760 1
+ 17 1252
= 11773 11774
spec 11179 118 11180
spec 11775 1 11776
subst 11762 11203 11763 11772 11777
subst 11762 11763 11756 11764 11778
= 11757 13
spec 11767 5 11768
refl 7467
law 11782
subst 11780 7466 11193 11781 11783
subst 11759 11202 11756 11779 11784
subst 11758 7467 11756 11785 11783
+ 118 13
+ 207 11648
= 11788 1
+ 5 2209
= 11790 8
refl 11638
law 11792
subst 11791 7466 11193 11781 11793
all 11613
spec 34 118 1164
spec 11795 1 11796
spec 10700 5 11797
subst 11789 11638 11756 11794 11798
= 11748 1252
refl 11668
law 11801
subst 11800 8 13 10967 11802
subst 11749 11787 11756 11799 11803
subst 11749 11756 7467 11786 11804
subst 11750 7466 103 11755 11805
subst 11749 104 17 11265 11806
mp 11746 11747 11807
intro 11808
mp 11745 1164 11809
intro 11810
gen 11811
mp 107 1164 11812
intro 11813
dne 11814
mp 11741 1164 11815
intro 11816
gen 11817
mp 107 1164 11818
intro 11819
dne 11820
intro 11821
intro 11822
gen 11823
gen 11824
gen 11825
mp 117 11737 11826
intro 11827
= 1794 1
spec 97 0 1164
= 1806 1
subst 11831 5 1 1164 3624
mp 11829 11830 11832
intro 11833
intro 11834
gen 11835
gen 11836
mp 102 11828 11837
intro 11838
= 10708 184
spec 91 51 1164
= 1 6
subst 11842 184 588 10728 10911
subst 10713 588 184 11843 10710
mp 11840 11841 11844
intro 11845
gen 11846
mp 94 11839 11847
intro 11848
spec 86 1 1164
spec 3 1 1164
mp 3 11850 11851
intro 11852
gen 11853
mp 89 11849 11854
intro 11855
= 3660 1
spec 81 0 1164
mp 11857 11858 10718
intro 11859
gen 11860
mp 84 11856 11861
intro 11862
* 1012 5
= 11864 1
* 1 18
* 5 1012
= 11867 1
+ 11378 61
+ 11242 11283
= 11870 1
+ 67 61
+ 139 11283
= 11873 3910
spec 63 1 1164
spec 62 5 11875
refl 11872
law 11877
subst 11874 61 56 11876 11878
+ 1 11283
= 11870 11880
spec 62 17 11875
refl 11869
law 11883
subst 11881 11378 67 11882 11884
subst 11871 11872 74 11879 11885
* 5 104
+ 11242 56
= 11887 11888
spec 71 1 1164
spec 70 17 11890
spec 11889 5 11891
subst 11868 11869 74 11886 11892
* 1012 1
* 1 1012
= 11894 11895
spec 63 18 1164
spec 11896 1 11897
subst 11865 11866 74 11893 11898
gen 11899
gen 11900
gen 11901
mp 78 11863 11902
intro 11903
* 17 10935
* 17 184
+ 66 11906
= 11905 11907
imp 69 11908
all 11909
* 5 3660
+ 56 1796
= 11911 11912
ind 69
* 17 1794
= 11915 1
= 66 1
+ 56 0
+ 66 0
= 11919 1099
= 1 1808
refl 1796
law 11922
subst 11921 1796 0 3627 11923
refl 11918
law 11925
subst 11920 0 1796 11924 11926
= 1 11919
add0 56
law 11929
subst 11928 11918 56 11930 11926
subst 11917 11918 11912 11927 11931
= 11915 67
refl 11911
law 11934
subst 11933 3660 1 10718 11935
subst 11916 56 11912 11932 11936
mp 11913 11914 11937
* 103 10949
= 11939 1
* 17 9
s 18
* 103 11942
= 11943 1
+ 65 17
* 103 18
+ 11946 103
= 11947 1
+ 68 17
+ 1014 139
+ 11950 103
= 11951 1
+ 67 17
+ 66 11953
+ 139 103
+ 1014 11955
= 11956 3739
* 103 6
= 1 11958
mulS 17 1
law 11960
refl 11906
law 11962
subst 11959 11906 11953 11961 11963
refl 11954
law 11965
subst 11957 11953 11906 11964 11966
+ 11950 1
+ 1014 3910
= 11968 11969
+ 4068 5
+ 11971 1
+ 4068 8
= 11972 11973
all 11974
spec 23 66 1164
spec 11975 67 11976
spec 11970 17 11977
subst 11952 11954 11907 11967 11978
= 11947 6190
refl 11945
law 11981
subst 11980 65 68 1164 11982
subst 11948 11949 11907 11979 11983
mulS 17 8
law 11985
subst 11944 11945 11907 11984 11986
= 11939 1119
addS 5 1
law 11989
refl 11905
law 11991
subst 11988 10935 9 11990 11992
subst 11940 11941 11907 11987 11993
intro 11994
gen 11995
mp 11910 11938 11996
gen 11997
gen 11998
mp 72 11904 11999
intro 12000
* 5 184
= 12002 9338
imp 62 12003
all 12004
* 1 0
= 12006 48
ind 62
= 1796 1
* 0 5
= 1 12010
spec 49 1 1164
refl 48
law 12013
subst 12011 48 0 12012 12014
mul0 1
law 12016
subst 12009 0 48 12015 12017
mp 12007 12008 12018
* 17 6
= 12020 1
+ 56 5
+ 66 17
= 12023 1
+ 61 5
* 6 17
= 1 12026
spec 59 1 1164
spec 58 5 12028
refl 9338
law 12030
subst 12027 9338 12025 12029 12031
= 12023 42
refl 12022
law 12034
subst 12033 56 61 1164 12035
subst 12024 12025 9338 12032 12036
mulS 5 1
law 12038
subst 12021 12022 9338 12037 12039
intro 12040
gen 12041
mp 12005 12019 12042
gen 12043
mp 64 12001 12044
intro 12045
* 6 184
+ 12002 184
= 12047 12048
imp 58 12049
all 12050
+ 12006 0
= 9491 12052
ind 58
= 9495 1
+ 1796 0
= 1 12056
add0 12006
law 12058
refl 12052
law 12060
subst 12057 12052 12006 12059 12061
= 1 1796
refl 12006
law 12064
subst 12063 12006 0 12017 12065
subst 1410 12006 12052 12062 12066
subst 12055 0 12052 12067 9499
mp 12053 12054 12068
* 159 6
= 12070 1
* 159 5
+ 12072 159
= 12073 1
+ 57 6
+ 66 5
+ 12076 159
= 12077 1
+ 57 5
s 12079
+ 12076 17
s 12081
= 12082 1
+ 12022 1
s 12084
+ 12023 5
s 12086
= 12087 1
+ 12022 184
+ 12023 6
= 12090 10937
= 1 12020
refl 12002
law 12093
subst 12092 12002 12022 12039 12094
refl 12089
law 12096
subst 12091 12022 12002 12095 12097
= 1 12090
addS 12022 1
law 12100
subst 12099 12089 12085 12101 12097
subst 12088 12089 12048 12098 12102
= 12082 184
+ 12076 1
+ 1099 5
= 12105 12106
+ 1014 5
+ 12108 1
+ 3739 5
= 12109 12110
all 12111
spec 29 56 1164
spec 12112 1 12113
spec 12107 5 12114
refl 12080
law 12116
subst 12104 12079 12084 12115 12117
subst 12083 12085 12048 12103 12118
addS 57 5
law 12120
subst 12078 12080 12048 12119 12121
= 12073 10941
subst 12123 55 57 1164 9634
subst 12074 12075 12048 12122 12124
mulS 6 1
law 12126
subst 12071 9632 12048 12125 12127
intro 12128
gen 12129
mp 12051 12069 12130
gen 12131
mp 60 12046 12132
intro 12133
* 51 184
= 12135 184
imp 53 12136
all 12137
* 51 0
= 12139 0
ind 53
mul0 51
law 12142
mp 12140 12141 12143
* 51 6
= 12145 1
+ 52 51
+ 216 51
= 12148 1
+ 52 0
s 12150
+ 216 0
s 12152
= 12153 1
s 52
= 217 184
refl 12155
law 12157
subst 12156 52 1 1164 12158
= 12153 184
add0 52
law 12161
refl 12151
law 12163
subst 12160 12150 52 12162 12164
subst 12154 12155 184 12159 12165
addS 52 0
law 12167
subst 12149 12151 184 12166 12168
mulS 51 1
law 12170
subst 12146 12147 184 12169 12171
intro 12172
gen 12173
mp 12138 12144 12174
mp 54 12134 12175
intro 12176
* 0 184
= 12178 0
imp 49 12179
all 12180
* 0 0
= 12182 0
ind 49
mul0 0
law 12185
mp 12183 12184 12186
* 0 6
= 12188 1
+ 48 0
+ 12010 0
= 12191 1
add0 48
law 12193
subst 12192 48 0 1164 12194
mulS 0 1
law 12196
subst 12189 12190 0 12195 12197
intro 12198
gen 12199
mp 12181 12187 12200
mp 50 12177 12201
intro 12202
= 104 25
imp 12204 1231
= 119 8
= 118 5
imp 12206 12207
all 12208
spec 40 17 1164
spec 12209 5 12210
spec 12205 1 12211
= 11050 1
spec 14 5 10709
subst 12213 13 8 12214 1164
subst 6537 42 8 12215 11093
mp 36 12212 12216
intro 12217
gen 12218
gen 12219
gen 12220
mp 47 12203 12221
intro 12222
+ 17 184
= 12224 10935
imp 12225 37
imp 38 12226
all 12227
= 1794 3660
imp 12229 95
ind 38
subst 11831 3660 1 10718 1164
subst 803 1794 1 12232 10956
intro 12233
mp 12230 12231 12234
= 11045 9
inj 25 8
law 12237
+ 103 6
= 12239 1
subst 12240 10935 9 11990 1164
= 1 12239
addS 17 1
law 12243
refl 12224
law 12245
subst 12242 12224 11045 12244 12246
subst 11048 12224 9 12241 12247
mp 12236 12238 12248
mp 36 1164 12249
intro 12250
intro 12251
gen 12252
mp 12228 12235 12253
gen 12254
gen 12255
mp 41 12223 12256
intro 12257
+ 103 18
= 12259 1
+ 1012 5
= 12261 1
+ 11648 1
+ 3648 1
+ 17 104
= 12264 12265
spec 11179 17 11180
spec 12266 1 12267
= 12261 13
spec 11061 5 11062
refl 19
law 12271
subst 12269 18 11648 12270 12272
subst 12262 12263 31 12268 12273
= 1 12261
+ 1012 1
+ 103 25
= 12276 12277
= 7467 11668
all 12279
spec 23 17 1164
spec 12280 5 12281
spec 12278 1 12282
subst 12275 19 20 12283 12272
subst 12260 19 31 12274 12284
gen 12285
gen 12286
gen 12287
mp 35 12258 12288
intro 12289
+ 17 13
+ 126 17
= 1 12292
spec 12280 1 12281
spec 11178 5 12294
refl 26
law 12296
subst 12293 26 12291 12295 12297
= 12259 104
refl 20
law 12300
subst 12299 8 13 10967 12301
subst 12260 12291 26 12298 12302
subst 12262 20 26 12303 12283
gen 12304
gen 12305
gen 12306
mp 30 12290 12307
intro 12308
+ 18 184
+ 17 10935
= 12310 12311
imp 21 12312
all 12313
+ 8 0
+ 5 3660
= 12315 12316
ind 21
+ 18 0
= 12319 1
= 18 25
= 1 1794
refl 3660
law 12323
subst 12322 3660 1 10718 12324
refl 8
law 12326
subst 12321 1 3660 12325 12327
add0 8
law 12329
subst 12320 8 12316 12328 12330
mp 12317 12318 12331
+ 1012 6
= 12333 1
s 19
s 12261
= 12336 1
s 20
s 12259
= 12339 1
+ 17 9
+ 103 11942
= 12342 104
= 1 10949
subst 12344 10935 9 11990 11014
refl 12341
law 12346
subst 12343 9 10935 12345 12347
= 1 12342
addS 17 8
law 12350
subst 12349 12341 12338 12351 12347
subst 12340 12341 12311 12348 12352
= 12336 184
refl 12335
law 12355
subst 12354 19 20 1164 12356
subst 12337 12338 12311 12353 12357
addS 18 1
law 12359
subst 12334 12335 12311 12358 12360
intro 12361
gen 12362
mp 12314 12332 12363
gen 12364
gen 12365
mp 24 12309 12366
intro 12367
+ 184 5
= 10935 12369
imp 14 12370
all 12371
= 3660 2
ind 14
= 1 1438
refl 2
law 12376
subst 12375 2 1 11851 12377
subst 11829 1 2 12378 10718
mp 12373 12374 12379
= 11942 1
s 13
+ 6 17
= 1 12383
spec 11 1 1164
spec 10 5 12385
refl 12369
law 12387
subst 12384 12369 12382 12386 12388
= 11942 184
refl 9
law 12391
subst 12390 8 13 1164 12392
subst 12381 12382 12369 12389 12393
subst 10950 9 12369 12394 11990
intro 12395
gen 12396
mp 12372 12380 12397
gen 12398
mp 16 12368 12399
intro 12400
+ 6 184
s 10935
= 12402 12403
imp 10 12404
all 12405
+ 184 0
= 12407 10714
ind 10
+ 6 0
= 12410 1
subst 10889 1 3660 12325 10911
add0 184
law 12413
subst 12411 184 10714 12412 12414
mp 12408 12409 12415
+ 159 6
= 12417 1
s 7
s 10951
= 12420 1
s 9
s 11942
= 12423 184
refl 12422
law 12425
subst 12424 9 10935 12345 12426
= 12420 184
refl 12419
law 12429
subst 12428 7 9 1164 12430
subst 12421 12422 12403 12427 12431
addS 6 1
law 12433
subst 12418 12419 12403 12432 12434
intro 12435
gen 12436
mp 12406 12416 12437
gen 12438
mp 12 12401 12439
intro 12440
+ 0 184
= 12442 184
imp 3 12443
all 12444
= 1791 0
ind 3
mp 12446 12447 3641
+ 0 6
= 12449 1
s 2
s 1438
= 12452 184
refl 12451
law 12454
subst 12453 2 1 1164 12455
addS 0 1
law 12457
subst 12450 12451 184 12456 12458
intro 12459
gen 12460
mp 12445 12448 12461
mp 4 12441 12462"
run_cmd FermatWeakPA.PeanisMeta.Checked.install ``target ``certificate `FermatWeakReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatWeakPA.Peanis.Derives .pa [] target :=
  (FermatWeakPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatWeakPA.Peanis.Env) : FermatWeakPA.Peanis.Holds ρ target :=
  FermatWeakPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatWeakPA.Peanis.Derives .pa [] .bot := FermatWeakPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → (((n1 = n2) → ((n1 = n3) → False)) → False))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → (((n1 = n2) → ((n1 = n3) → False)) → False)))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False) → (((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → (((n1 = n2) → ((n1 = n3) → False)) → False)))))))))))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → (((n1 = n2) → ((n1 = n3) → False)) → False))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False) → False)) → False)) :=
  FermatWeakPA.Peanis.export_negative verified FermatWeakPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → ((n1 = n2) ∧ (n1 = n3)))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → ((n1 = n2) ∧ (n1 = n3))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))))) ∧ (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → ((n1 = n2) ∧ (n1 = n3))))))))))))))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → ((n1 = n2) ∧ (n1 = n3)))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))))))) :=
  FermatWeakPA.Peanis.export_correct verified FermatWeakPA.Peanis.emptyEnv em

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
end FermatWeakReplay
