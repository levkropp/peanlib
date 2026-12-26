-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatIntEquivReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatIntEquivPA.Peanis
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

end FermatIntEquivPA.Peanis



namespace FermatIntEquivPA.Peanis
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

end FermatIntEquivPA.Peanis



namespace FermatIntEquivPA.Peanis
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

end FermatIntEquivPA.Peanis



namespace FermatIntEquivPA.Peanis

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

end FermatIntEquivPA.Peanis



namespace FermatIntEquivPA.Peanis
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

end FermatIntEquivPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatIntEquivPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatIntEquivPA.Peanis.Term.var
  | "z" => some ``FermatIntEquivPA.Peanis.Term.zero
  | "s" => some ``FermatIntEquivPA.Peanis.Term.succ
  | "+" => some ``FermatIntEquivPA.Peanis.Term.add
  | "*" => some ``FermatIntEquivPA.Peanis.Term.mul
  | "bot" => some ``FermatIntEquivPA.Peanis.Form.bot
  | "=" => some ``FermatIntEquivPA.Peanis.Form.eq
  | "in" => some ``FermatIntEquivPA.Peanis.Form.mem
  | "imp" => some ``FermatIntEquivPA.Peanis.Form.imp
  | "all" => some ``FermatIntEquivPA.Peanis.Form.allN
  | "allS" => some ``FermatIntEquivPA.Peanis.Form.allS
  | "refl" => some ``FermatIntEquivPA.Peanis.Law.refl
  | "inj" => some ``FermatIntEquivPA.Peanis.Law.injective
  | "nz" => some ``FermatIntEquivPA.Peanis.Law.nonzero
  | "add0" => some ``FermatIntEquivPA.Peanis.Law.addZero
  | "addS" => some ``FermatIntEquivPA.Peanis.Law.addSucc
  | "mul0" => some ``FermatIntEquivPA.Peanis.Law.mulZero
  | "mulS" => some ``FermatIntEquivPA.Peanis.Law.mulSucc
  | "?" => some ``FermatIntEquivPA.Peanis.Proof.hole
  | "hyp" => some ``FermatIntEquivPA.Peanis.Proof.hyp
  | "law" => some ``FermatIntEquivPA.Peanis.Proof.law
  | "intro" => some ``FermatIntEquivPA.Peanis.Proof.intro
  | "mp" => some ``FermatIntEquivPA.Peanis.Proof.app
  | "dne" => some ``FermatIntEquivPA.Peanis.Proof.dne
  | "gen" => some ``FermatIntEquivPA.Peanis.Proof.genN
  | "genS" => some ``FermatIntEquivPA.Peanis.Proof.genS
  | "spec" => some ``FermatIntEquivPA.Peanis.Proof.specN
  | "specS" => some ``FermatIntEquivPA.Peanis.Proof.specS
  | "subst" => some ``FermatIntEquivPA.Peanis.Proof.subst
  | "ind" => some ``FermatIntEquivPA.Peanis.Proof.ind
  | "comp" => some ``FermatIntEquivPA.Peanis.Proof.comp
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

elab "fermat_int_equiv_pa_table% " table:str : term => readTable constructorName table.getString

end FermatIntEquivPA.Peanis.Export



namespace FermatIntEquivPA.PeanisMeta.Direct
open FermatIntEquivPA.Peanis Lean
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
  | term (t : FermatIntEquivPA.Peanis.Term)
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

def termM : FermatIntEquivPA.Peanis.Term → M Expr
  | .var n => do aM ``FermatIntEquivPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatIntEquivPA.Peanis.Term.zero
  | .succ x => do aM ``FermatIntEquivPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatIntEquivPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatIntEquivPA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatIntEquivPA.PeanisMeta.Direct

open FermatIntEquivPA.Peanis Lean
namespace FermatIntEquivPA.PeanisMeta.Checked
open FermatIntEquivPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatIntEquivPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatIntEquivPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatIntEquivPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatIntEquivPA.PeanisMeta.Checked

namespace FermatIntEquivPA.PeanisMeta.Checked
open FermatIntEquivPA.Peanis Lean Direct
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
end FermatIntEquivPA.PeanisMeta.Checked



namespace FermatIntEquivReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatIntEquivPA.Peanis.Form :=
  fermat_int_equiv_pa_table% "v n5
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
v n12
= 217 1
imp 218 3
= 34 1
imp 220 3
= 56 1
imp 222 3
v n18
= 33 224
imp 225 3
all 226
imp 227 3
v n17
* 15 229
s 230
+ 231 13
= 232 62
imp 233 3
all 234
imp 235 3
+ 67 230
= 5 237
imp 238 3
all 239
imp 240 3
imp 241 3
imp 236 242
imp 243 3
imp 55 244
imp 228 245
all 246
all 247
s 217
+ 249 13
v n16
s 251
* 252 15
s 253
= 250 254
imp 255 3
all 256
imp 257 3
* 13 254
+ 259 217
= 22 260
imp 261 3
all 262
imp 263 3
imp 264 3
imp 258 265
imp 266 3
imp 267 3
imp 248 268
imp 269 3
imp 270 3
imp 31 271
imp 272 3
imp 273 3
all 274
imp 275 3
imp 276 3
all 277
imp 278 3
* 15 251
s 280
+ 281 13
= 282 62
imp 283 3
all 284
imp 285 3
+ 67 280
= 5 287
imp 288 3
all 289
imp 290 3
imp 291 3
imp 286 292
imp 293 3
imp 55 294
imp 228 295
all 296
all 297
s 34
+ 299 13
= 300 254
imp 301 3
all 302
imp 303 3
+ 259 34
= 22 305
imp 306 3
all 307
imp 308 3
imp 309 3
imp 304 310
imp 311 3
imp 312 3
imp 298 313
imp 314 3
imp 315 3
imp 31 316
imp 317 3
imp 318 3
all 319
imp 320 3
imp 321 3
all 322
imp 323 3
v n15
* 15 325
s 326
+ 327 13
= 328 62
imp 329 3
all 330
imp 331 3
+ 67 326
= 5 333
imp 334 3
all 335
imp 336 3
imp 337 3
imp 332 338
imp 339 3
imp 55 340
imp 228 341
all 342
all 343
s 56
+ 345 13
= 346 254
imp 347 3
all 348
imp 349 3
+ 259 56
= 22 351
imp 352 3
all 353
imp 354 3
imp 355 3
imp 350 356
imp 357 3
imp 358 3
imp 344 359
imp 360 3
imp 361 3
imp 31 362
imp 363 3
imp 364 3
all 365
imp 366 3
imp 367 3
all 368
imp 369 3
= 12 1
v n6
v n13
= 372 373
imp 371 374
+ 11 13
= 376 12
imp 377 3
all 378
imp 379 3
v n7
s 381
+ 382 13
= 383 12
imp 384 3
all 385
imp 386 3
* 12 13
+ 388 381
v n14
= 389 390
imp 391 3
all 392
imp 393 3
imp 394 3
imp 387 395
imp 396 3
imp 380 397
imp 398 3
imp 375 399
imp 400 3
+ 0 5
= 402 82
* 0 5
= 404 1
= 372 1
imp 406 6
imp 407 3
imp 405 408
imp 409 3
imp 410 3
imp 403 411
imp 412 3
+ 8 22
= 414 156
* 8 22
= 416 1
= 22 1
imp 406 418
imp 419 3
imp 417 420
imp 421 3
imp 422 3
imp 415 423
imp 424 3
+ 15 13
= 426 381
* 15 13
= 428 1
= 13 1
imp 406 430
imp 431 3
imp 429 432
imp 433 3
imp 434 3
imp 427 435
imp 436 3
+ 0 8
+ 438 13
+ 5 22
+ 440 15
= 439 441
imp 442 3
imp 437 443
imp 425 444
imp 413 445
imp 401 446
imp 370 447
imp 324 448
imp 279 449
imp 223 450
imp 221 451
imp 219 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
imp 216 466
imp 466 216
imp 468 3
imp 467 469
imp 470 3
all 471"
noncomputable def certificate : FermatIntEquivPA.Peanis.Proof :=
  fermat_int_equiv_pa_table% "z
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
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 99 80
= 8 17
imp 183 80
all 184
imp 185 80
imp 182 186
all 187
all 188
imp 169 168
imp 99 190
all 191
all 192
imp 186 95
imp 99 194
all 195
all 196
+ 51 1
= 198 17
imp 199 80
all 200
imp 201 80
= 198 5
imp 203 80
all 204
imp 205 80
= 198 66
imp 207 80
all 208
imp 209 80
imp 206 210
imp 202 211
all 212
all 213
= 18 1
= 66 0
= 17 1
= 5 0
imp 218 80
imp 217 219
imp 220 80
imp 221 80
= 17 0
imp 223 169
imp 224 80
imp 222 225
imp 216 226
imp 215 227
all 228
all 229
all 230
= 7 17
imp 232 80
all 233
imp 234 80
imp 182 235
all 236
all 237
s 118
+ 239 1
v n5
s 241
= 240 242
imp 243 80
all 244
imp 245 80
* 239 5
+ 247 103
= 248 241
* 239 1
+ 250 17
= 251 241
imp 252 186
imp 249 253
imp 246 254
all 255
all 256
all 257
all 258
all 259
all 260
s 103
= 151 262
imp 263 80
all 264
imp 265 80
* 262 1
+ 267 17
= 268 118
imp 269 80
all 270
imp 271 80
imp 272 80
imp 266 273
imp 274 80
= 7 262
imp 276 80
all 277
imp 278 80
+ 267 5
= 280 118
imp 281 80
all 282
imp 283 80
imp 284 80
imp 279 285
imp 286 80
imp 287 95
imp 275 288
all 289
all 290
all 291
all 292
* 150 103
s 294
= 7 295
imp 296 80
all 297
imp 298 80
* 1 295
+ 300 5
= 118 301
imp 302 80
all 303
imp 304 80
imp 305 80
imp 299 306
imp 307 80
* 295 1
+ 309 5
= 310 118
imp 311 80
all 312
imp 313 80
imp 314 80
imp 299 315
imp 316 80
imp 308 317
all 318
all 319
all 320
all 321
* 262 118
s 323
= 151 324
imp 325 80
all 326
imp 327 80
* 1 324
+ 329 17
= 241 330
imp 331 80
all 332
imp 333 80
imp 334 80
imp 328 335
imp 336 80
= 7 324
imp 338 80
all 339
imp 340 80
+ 329 5
= 241 342
imp 343 80
all 344
imp 345 80
imp 346 80
imp 341 347
imp 348 80
imp 349 95
imp 337 350
all 351
all 352
all 353
all 354
all 355
s 51
+ 357 1
* 51 5
s 359
= 358 360
imp 361 80
all 362
imp 363 80
* 1 360
+ 365 51
= 17 366
imp 367 80
all 368
imp 369 80
imp 370 80
imp 364 371
imp 372 80
= 151 0
imp 374 80
all 375
imp 376 80
v n6
* 5 378
s 379
+ 380 1
s 150
* 382 103
s 383
= 381 384
imp 385 80
all 386
imp 387 80
* 1 384
+ 389 379
= 118 390
imp 391 80
all 392
imp 393 80
imp 394 80
imp 388 395
imp 396 80
imp 308 397
imp 377 398
all 399
all 400
+ 262 1
= 402 360
imp 403 80
all 404
imp 405 80
+ 365 103
= 17 407
imp 408 80
all 409
imp 410 80
imp 411 80
imp 406 412
imp 413 80
imp 414 80
imp 401 415
imp 416 80
imp 417 80
imp 373 418
imp 419 80
imp 420 80
all 421
imp 422 80
imp 423 80
all 424
imp 425 80
= 1 51
imp 426 427
all 428
all 429
= 198 6
imp 431 80
all 432
imp 433 80
all 434
= 280 17
imp 436 80
all 437
imp 438 80
imp 439 80
imp 279 440
imp 441 80
imp 442 80
all 443
imp 444 80
all 445
all 446
imp 317 308
all 448
all 449
all 450
all 451
imp 308 80
all 453
imp 454 80
all 455
all 456
all 457
s 378
= 151 459
imp 460 80
all 461
imp 462 80
v n7
* 5 464
s 465
+ 466 1
= 467 384
imp 468 80
all 469
imp 470 80
+ 389 465
= 118 472
imp 473 80
all 474
imp 475 80
imp 476 80
imp 471 477
imp 478 80
imp 308 479
imp 463 480
all 481
all 482
s 239
* 484 5
s 485
= 402 486
imp 487 80
all 488
imp 489 80
* 1 486
+ 491 103
= 17 492
imp 493 80
all 494
imp 495 80
imp 496 80
imp 490 497
imp 498 80
imp 499 80
imp 483 500
imp 501 80
imp 502 80
imp 373 503
imp 504 80
imp 505 80
all 506
imp 507 80
imp 508 80
all 509
imp 510 80
= 151 464
imp 512 80
all 513
imp 514 80
v n8
* 5 516
s 517
+ 518 1
= 519 384
imp 520 80
all 521
imp 522 80
+ 389 517
= 118 524
imp 525 80
all 526
imp 527 80
imp 528 80
imp 523 529
imp 530 80
imp 308 531
imp 515 532
all 533
all 534
* 242 5
s 536
= 402 537
imp 538 80
all 539
imp 540 80
* 1 537
+ 542 103
= 17 543
imp 544 80
all 545
imp 546 80
imp 547 80
imp 541 548
imp 549 80
imp 550 80
imp 535 551
imp 552 80
imp 553 80
imp 373 554
imp 555 80
imp 556 80
all 557
imp 558 80
imp 559 80
all 560
imp 561 80
* 1 103
= 5 563
imp 564 80
imp 562 565
imp 566 80
imp 567 80
all 568
imp 569 80
imp 511 570
all 571
all 572
all 573
= 151 378
imp 575 80
all 576
imp 577 80
imp 578 480
all 579
all 580
s 247
= 402 582
imp 583 80
all 584
imp 585 80
* 1 582
+ 587 103
= 17 588
imp 589 80
all 590
imp 591 80
imp 592 80
imp 586 593
imp 594 80
imp 595 80
imp 581 596
imp 597 80
imp 598 80
imp 373 599
imp 600 80
imp 601 80
all 602
imp 603 80
imp 604 80
all 605
imp 606 80
imp 607 206
all 608
all 609
imp 206 610
all 611
= 241 0
imp 613 80
= 118 0
imp 615 80
= 103 0
imp 617 80
v n11
= 151 619
imp 620 80
all 621
imp 622 80
v n10
* 5 624
s 625
+ 626 1
= 627 384
imp 628 80
all 629
imp 630 80
+ 389 625
= 118 632
imp 633 80
all 634
imp 635 80
imp 636 80
imp 631 637
imp 638 80
imp 308 639
imp 623 640
all 641
all 642
+ 242 1
v n9
s 645
* 646 5
s 647
= 644 648
imp 649 80
all 650
imp 651 80
* 1 648
+ 653 241
= 17 654
imp 655 80
all 656
imp 657 80
imp 658 80
imp 652 659
imp 660 80
imp 661 80
imp 643 662
imp 663 80
imp 664 80
imp 373 665
imp 666 80
imp 667 80
all 668
imp 669 80
imp 670 80
all 671
imp 672 80
* 5 645
s 674
+ 675 1
= 676 384
imp 677 80
all 678
imp 679 80
+ 389 674
= 118 681
imp 682 80
all 683
imp 684 80
imp 685 80
imp 680 686
imp 687 80
imp 308 688
imp 623 689
all 690
all 691
= 240 648
imp 693 80
all 694
imp 695 80
+ 653 118
= 17 697
imp 698 80
all 699
imp 700 80
imp 701 80
imp 696 702
imp 703 80
imp 704 80
imp 692 705
imp 706 80
imp 707 80
imp 373 708
imp 709 80
imp 710 80
all 711
imp 712 80
imp 713 80
all 714
imp 715 80
imp 623 532
all 717
all 718
= 402 648
imp 720 80
all 721
imp 722 80
+ 653 103
= 17 724
imp 725 80
all 726
imp 727 80
imp 728 80
imp 723 729
imp 730 80
imp 731 80
imp 719 732
imp 733 80
imp 734 80
imp 373 735
imp 736 80
imp 737 80
all 738
imp 739 80
imp 740 80
all 741
imp 742 80
imp 215 80
imp 743 744
imp 716 745
imp 673 746
imp 618 747
imp 616 748
imp 614 749
all 750
all 751
all 752
all 753
all 754
all 755
v n12
= 757 0
imp 758 80
= 619 0
imp 760 80
= 624 0
imp 762 80
v n18
= 151 764
imp 765 80
all 766
imp 767 80
v n17
* 5 769
s 770
+ 771 1
= 772 384
imp 773 80
all 774
imp 775 80
+ 389 770
= 118 777
imp 778 80
all 779
imp 780 80
imp 781 80
imp 776 782
imp 783 80
imp 308 784
imp 768 785
all 786
all 787
s 757
+ 789 1
v n16
s 791
* 792 5
s 793
= 790 794
imp 795 80
all 796
imp 797 80
* 1 794
+ 799 757
= 17 800
imp 801 80
all 802
imp 803 80
imp 804 80
imp 798 805
imp 806 80
imp 807 80
imp 788 808
imp 809 80
imp 810 80
imp 373 811
imp 812 80
imp 813 80
all 814
imp 815 80
imp 816 80
all 817
imp 818 80
* 5 791
s 820
+ 821 1
= 822 384
imp 823 80
all 824
imp 825 80
+ 389 820
= 118 827
imp 828 80
all 829
imp 830 80
imp 831 80
imp 826 832
imp 833 80
imp 308 834
imp 768 835
all 836
all 837
s 619
+ 839 1
= 840 794
imp 841 80
all 842
imp 843 80
+ 799 619
= 17 845
imp 846 80
all 847
imp 848 80
imp 849 80
imp 844 850
imp 851 80
imp 852 80
imp 838 853
imp 854 80
imp 855 80
imp 373 856
imp 857 80
imp 858 80
all 859
imp 860 80
imp 861 80
all 862
imp 863 80
v n15
* 5 865
s 866
+ 867 1
= 868 384
imp 869 80
all 870
imp 871 80
+ 389 866
= 118 873
imp 874 80
all 875
imp 876 80
imp 877 80
imp 872 878
imp 879 80
imp 308 880
imp 768 881
all 882
all 883
s 624
+ 885 1
= 886 794
imp 887 80
all 888
imp 889 80
+ 799 624
= 17 891
imp 892 80
all 893
imp 894 80
imp 895 80
imp 890 896
imp 897 80
imp 898 80
imp 884 899
imp 900 80
imp 901 80
imp 373 902
imp 903 80
imp 904 80
all 905
imp 906 80
imp 907 80
all 908
imp 909 80
= 357 0
v n13
= 378 912
imp 911 913
= 198 357
imp 915 80
all 916
imp 917 80
s 464
+ 919 1
= 920 357
imp 921 80
all 922
imp 923 80
* 357 1
+ 925 464
v n14
= 926 927
imp 928 80
all 929
imp 930 80
imp 931 80
imp 924 932
imp 933 80
imp 918 934
imp 935 80
imp 914 936
imp 937 80
+ 241 118
= 939 645
* 241 118
= 941 0
= 378 0
imp 943 615
imp 944 80
imp 942 945
imp 946 80
imp 947 80
imp 940 948
imp 949 80
+ 103 17
= 951 516
* 103 17
= 953 0
imp 943 223
imp 955 80
imp 954 956
imp 957 80
imp 958 80
imp 952 959
imp 960 80
= 8 464
= 56 0
imp 943 173
imp 964 80
imp 963 965
imp 966 80
imp 967 80
imp 962 968
imp 969 80
+ 241 103
+ 971 1
+ 124 5
= 972 973
imp 974 80
imp 970 975
imp 961 976
imp 950 977
imp 938 978
imp 910 979
imp 864 980
imp 819 981
imp 763 982
imp 761 983
imp 759 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
imp 756 998
all 999
imp 206 179
all 1001
= 7 103
imp 1003 80
all 1004
imp 1005 80
+ 66 1
= 1007 103
imp 1008 80
imp 1006 1009
imp 1010 80
imp 1011 80
all 1012
imp 1013 80
imp 1014 80
all 1015
imp 1016 80
imp 206 1017
all 1018
all 1019
= 1 103
imp 223 1021
= 198 103
imp 1023 80
all 1024
imp 1025 80
* 103 1
+ 1027 5
= 1028 118
imp 1029 80
all 1030
imp 1031 80
imp 1032 80
imp 1006 1033
imp 1034 80
imp 1026 1035
imp 1036 80
imp 1022 1037
imp 1038 80
imp 1011 1039
all 1040
all 1041
all 1042
all 1043
= 1 17
imp 218 1045
+ 67 5
= 1047 103
imp 1048 80
all 1049
imp 1050 80
imp 1051 80
imp 235 1052
imp 1053 80
imp 202 1054
imp 1055 80
imp 1046 1056
imp 1057 80
imp 1058 80
all 1059
imp 1060 80
all 1061
all 1062
imp 998 756
all 1064
hyp
spec 999 1 1066
mp 756 1067 1066
intro 1068
mp 999 1066 1069
spec 1064 1 1066
mp 998 1071 1066
intro 1072
mp 1064 1070 1073
intro 1074
gen 1075
intro 1076
= 1 464
imp 911 1078
= 7 357
imp 1080 80
all 1081
imp 1082 80
+ 925 5
= 1084 516
imp 1085 80
all 1086
imp 1087 80
imp 1088 80
imp 1083 1089
imp 1090 80
imp 918 1091
imp 1092 80
imp 1079 1093
imp 1094 80
imp 1095 80
all 1096
= 1 516
imp 218 1098
= 1047 645
imp 1100 80
all 1101
imp 1102 80
imp 1103 80
imp 235 1104
imp 1105 80
imp 202 1106
imp 1107 80
imp 1099 1108
imp 1109 80
imp 1110 80
all 1111
imp 1112 80
spec 1062 378 1066
spec 1113 357 1114
+ 951 0
+ 0 0
+ 1117 5
= 1116 1118
+ 5 0
= 1120 5
* 5 0
= 1122 0
= 0 0
imp 173 1124
imp 1125 80
imp 1123 1126
imp 1127 80
imp 1128 80
imp 1121 1129
imp 1130 80
+ 17 0
= 1132 17
* 17 0
= 1134 0
imp 1135 1126
imp 1136 80
imp 1137 80
imp 1133 1138
imp 1139 80
+ 103 0
= 1141 103
* 103 0
= 1143 0
imp 1144 1126
imp 1145 80
imp 1146 80
imp 1142 1147
imp 1148 80
= 151 757
imp 1150 80
all 1151
imp 1152 80
imp 1153 689
all 1154
all 1155
* 885 5
s 1157
= 240 1158
imp 1159 80
all 1160
imp 1161 80
* 1 1158
+ 1163 118
= 17 1164
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
imp 1162 1169
imp 1170 80
imp 1171 80
imp 1156 1172
imp 1173 80
imp 1174 80
imp 373 1175
imp 1176 80
imp 1177 80
all 1178
imp 1179 80
imp 1180 80
all 1181
imp 1182 80
imp 1153 640
all 1184
all 1185
= 644 1158
imp 1187 80
all 1188
imp 1189 80
+ 1163 241
= 17 1191
imp 1192 80
all 1193
imp 1194 80
imp 1195 80
imp 1190 1196
imp 1197 80
imp 1198 80
imp 1186 1199
imp 1200 80
imp 1201 80
imp 373 1202
imp 1203 80
imp 1204 80
all 1205
imp 1206 80
imp 1207 80
all 1208
imp 1209 80
* 5 619
s 1211
+ 1212 1
= 1213 384
imp 1214 80
all 1215
imp 1216 80
+ 389 1211
= 118 1218
imp 1219 80
all 1220
imp 1221 80
imp 1222 80
imp 1217 1223
imp 1224 80
imp 308 1225
imp 1153 1226
all 1227
all 1228
+ 459 1
= 1230 1158
imp 1231 80
all 1232
imp 1233 80
+ 1163 378
= 17 1235
imp 1236 80
all 1237
imp 1238 80
imp 1239 80
imp 1234 1240
imp 1241 80
imp 1242 80
imp 1229 1243
imp 1244 80
imp 1245 80
imp 373 1246
imp 1247 80
imp 1248 80
all 1249
imp 1250 80
imp 1251 80
all 1252
imp 1253 80
imp 943 80
= 464 0
imp 1256 80
= 151 912
imp 1258 80
all 1259
imp 1260 80
* 5 757
s 1262
+ 1263 1
= 1264 384
imp 1265 80
all 1266
imp 1267 80
+ 389 1262
= 118 1269
imp 1270 80
all 1271
imp 1272 80
imp 1273 80
imp 1268 1274
imp 1275 80
imp 308 1276
imp 1261 1277
all 1278
all 1279
* 839 5
s 1281
= 920 1282
imp 1283 80
all 1284
imp 1285 80
* 1 1282
+ 1287 464
= 17 1288
imp 1289 80
all 1290
imp 1291 80
imp 1292 80
imp 1286 1293
imp 1294 80
imp 1295 80
imp 1280 1296
imp 1297 80
imp 1298 80
imp 373 1299
imp 1300 80
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
all 1305
imp 1306 80
imp 1261 1226
all 1308
all 1309
= 1230 1282
imp 1311 80
all 1312
imp 1313 80
+ 1287 378
= 17 1315
imp 1316 80
all 1317
imp 1318 80
imp 1319 80
imp 1314 1320
imp 1321 80
imp 1322 80
imp 1310 1323
imp 1324 80
imp 1325 80
imp 373 1326
imp 1327 80
imp 1328 80
all 1329
imp 1330 80
imp 1331 80
all 1332
imp 1333 80
imp 1261 640
all 1335
all 1336
= 644 1282
imp 1338 80
all 1339
imp 1340 80
+ 1287 241
= 17 1342
imp 1343 80
all 1344
imp 1345 80
imp 1346 80
imp 1341 1347
imp 1348 80
imp 1349 80
imp 1337 1350
imp 1351 80
imp 1352 80
imp 373 1353
imp 1354 80
imp 1355 80
all 1356
imp 1357 80
imp 1358 80
all 1359
imp 1360 80
= 5 516
imp 911 1362
= 151 357
imp 1364 80
all 1365
imp 1366 80
+ 925 17
= 1368 645
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
imp 1367 1373
imp 1374 80
imp 918 1375
imp 1376 80
imp 1363 1377
imp 1378 80
+ 118 0
= 1380 118
* 118 0
= 1382 0
imp 218 1124
imp 1384 80
imp 1383 1385
imp 1386 80
imp 1387 80
imp 1381 1388
imp 1389 80
imp 1144 1385
imp 1391 80
imp 1392 80
imp 1142 1393
imp 1394 80
= 25 17
= 67 0
imp 218 173
imp 1398 80
imp 1397 1399
imp 1400 80
imp 1401 80
imp 1396 1402
imp 1403 80
+ 118 103
+ 1405 1
+ 1117 17
= 1406 1407
imp 1408 80
imp 1404 1409
imp 1395 1410
imp 1390 1411
imp 1379 1412
imp 1361 1413
imp 1334 1414
imp 1307 1415
imp 614 1416
imp 1255 1417
imp 1257 1418
= 516 0
imp 1420 80
= 151 927
imp 1422 80
all 1423
imp 1424 80
* 5 912
s 1426
+ 1427 1
= 1428 384
imp 1429 80
all 1430
imp 1431 80
+ 389 1426
= 118 1433
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
imp 1432 1438
imp 1439 80
imp 308 1440
imp 1425 1441
all 1442
all 1443
s 516
+ 1445 1
* 789 5
s 1447
= 1446 1448
imp 1449 80
all 1450
imp 1451 80
* 1 1448
+ 1453 516
= 17 1454
imp 1455 80
all 1456
imp 1457 80
imp 1458 80
imp 1452 1459
imp 1460 80
imp 1461 80
imp 1444 1462
imp 1463 80
imp 1464 80
imp 373 1465
imp 1466 80
imp 1467 80
all 1468
imp 1469 80
imp 1470 80
all 1471
imp 1472 80
imp 1425 1277
all 1474
all 1475
= 920 1448
imp 1477 80
all 1478
imp 1479 80
+ 1453 464
= 17 1481
imp 1482 80
all 1483
imp 1484 80
imp 1485 80
imp 1480 1486
imp 1487 80
imp 1488 80
imp 1476 1489
imp 1490 80
imp 1491 80
imp 373 1492
imp 1493 80
imp 1494 80
all 1495
imp 1496 80
imp 1497 80
all 1498
imp 1499 80
imp 1425 1226
all 1501
all 1502
= 1230 1448
imp 1504 80
all 1505
imp 1506 80
+ 1453 378
= 17 1508
imp 1509 80
all 1510
imp 1511 80
imp 1512 80
imp 1507 1513
imp 1514 80
imp 1515 80
imp 1503 1516
imp 1517 80
imp 1518 80
imp 373 1519
imp 1520 80
imp 1521 80
all 1522
imp 1523 80
imp 1524 80
all 1525
imp 1526 80
= 17 645
imp 911 1528
= 402 357
imp 1530 80
all 1531
imp 1532 80
+ 925 103
= 1534 624
imp 1535 80
all 1536
imp 1537 80
imp 1538 80
imp 1533 1539
imp 1540 80
imp 918 1541
imp 1542 80
imp 1529 1543
imp 1544 80
+ 241 0
= 1546 241
* 241 0
= 1548 0
imp 223 1124
imp 1550 80
imp 1549 1551
imp 1552 80
imp 1553 80
imp 1547 1554
imp 1555 80
imp 1383 1551
imp 1557 80
imp 1558 80
imp 1381 1559
imp 1560 80
= 8 103
imp 223 173
imp 1563 80
imp 963 1564
imp 1565 80
imp 1566 80
imp 1562 1567
imp 1568 80
+ 939 1
= 1570 1118
imp 1571 80
imp 1569 1572
imp 1561 1573
imp 1556 1574
imp 1545 1575
imp 1527 1576
imp 1500 1577
imp 1473 1578
imp 1255 1579
imp 1257 1580
imp 1421 1581
all 1582
= 645 0
imp 1584 80
= 151 865
imp 1586 80
all 1587
imp 1588 80
* 5 927
s 1590
+ 1591 1
= 1592 384
imp 1593 80
all 1594
imp 1595 80
+ 389 1590
= 118 1597
imp 1598 80
all 1599
imp 1600 80
imp 1601 80
imp 1596 1602
imp 1603 80
imp 308 1604
imp 1589 1605
all 1606
all 1607
+ 646 1
s 912
* 1610 5
s 1611
= 1609 1612
imp 1613 80
all 1614
imp 1615 80
* 1 1612
+ 1617 645
= 17 1618
imp 1619 80
all 1620
imp 1621 80
imp 1622 80
imp 1616 1623
imp 1624 80
imp 1625 80
imp 1608 1626
imp 1627 80
imp 1628 80
imp 373 1629
imp 1630 80
imp 1631 80
all 1632
imp 1633 80
imp 1634 80
all 1635
imp 1636 80
imp 1589 1441
all 1638
all 1639
= 1446 1612
imp 1641 80
all 1642
imp 1643 80
+ 1617 516
= 17 1645
imp 1646 80
all 1647
imp 1648 80
imp 1649 80
imp 1644 1650
imp 1651 80
imp 1652 80
imp 1640 1653
imp 1654 80
imp 1655 80
imp 373 1656
imp 1657 80
imp 1658 80
all 1659
imp 1660 80
imp 1661 80
all 1662
imp 1663 80
imp 1589 1277
all 1665
all 1666
= 920 1612
imp 1668 80
all 1669
imp 1670 80
+ 1617 464
= 17 1672
imp 1673 80
all 1674
imp 1675 80
imp 1676 80
imp 1671 1677
imp 1678 80
imp 1679 80
imp 1667 1680
imp 1681 80
imp 1682 80
imp 373 1683
imp 1684 80
imp 1685 80
all 1686
imp 1687 80
imp 1688 80
all 1689
imp 1690 80
= 103 624
imp 911 1692
= 240 357
imp 1694 80
all 1695
imp 1696 80
+ 925 118
= 1698 619
imp 1699 80
all 1700
imp 1701 80
imp 1702 80
imp 1697 1703
imp 1704 80
imp 918 1705
imp 1706 80
imp 1693 1707
imp 1708 80
+ 378 0
= 1710 378
* 378 0
= 1712 0
imp 617 1124
imp 1714 80
imp 1713 1715
imp 1716 80
imp 1717 80
imp 1711 1718
imp 1719 80
+ 241 17
= 1721 241
* 241 17
= 1723 0
imp 617 223
imp 1725 80
imp 1724 1726
imp 1727 80
imp 1728 80
imp 1722 1729
imp 1730 80
= 8 118
imp 617 173
imp 1733 80
imp 963 1734
imp 1735 80
imp 1736 80
imp 1732 1737
imp 1738 80
+ 378 241
+ 1740 1
+ 0 17
+ 1742 5
= 1741 1743
imp 1744 80
imp 1739 1745
imp 1731 1746
imp 1720 1747
imp 1709 1748
imp 1691 1749
imp 1664 1750
imp 1637 1751
imp 1257 1752
imp 1421 1753
imp 1585 1754
all 1755
all 1756
= 151 791
imp 1758 80
all 1759
imp 1760 80
imp 1761 881
all 1762
all 1763
s 927
* 1765 5
s 1766
= 886 1767
imp 1768 80
all 1769
imp 1770 80
* 1 1767
+ 1772 624
= 17 1773
imp 1774 80
all 1775
imp 1776 80
imp 1777 80
imp 1771 1778
imp 1779 80
imp 1780 80
imp 1764 1781
imp 1782 80
imp 1783 80
imp 373 1784
imp 1785 80
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
all 1790
imp 1791 80
imp 1761 1605
all 1793
all 1794
= 1609 1767
imp 1796 80
all 1797
imp 1798 80
+ 1772 645
= 17 1800
imp 1801 80
all 1802
imp 1803 80
imp 1804 80
imp 1799 1805
imp 1806 80
imp 1807 80
imp 1795 1808
imp 1809 80
imp 1810 80
imp 373 1811
imp 1812 80
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
all 1817
imp 1818 80
imp 1761 1441
all 1820
all 1821
= 1446 1767
imp 1823 80
all 1824
imp 1825 80
+ 1772 516
= 17 1827
imp 1828 80
all 1829
imp 1830 80
imp 1831 80
imp 1826 1832
imp 1833 80
imp 1834 80
imp 1822 1835
imp 1836 80
imp 1837 80
imp 373 1838
imp 1839 80
imp 1840 80
all 1841
imp 1842 80
imp 1843 80
all 1844
imp 1845 80
= 118 619
imp 911 1847
= 644 357
imp 1849 80
all 1850
imp 1851 80
+ 925 241
= 1853 757
imp 1854 80
all 1855
imp 1856 80
imp 1857 80
imp 1852 1858
imp 1859 80
imp 918 1860
imp 1861 80
imp 1848 1862
imp 1863 80
+ 464 0
= 1865 464
* 464 0
= 1867 0
imp 615 1124
imp 1869 80
imp 1868 1870
imp 1871 80
imp 1872 80
imp 1866 1873
imp 1874 80
= 951 378
imp 615 223
imp 1877 80
imp 954 1878
imp 1879 80
imp 1880 80
imp 1876 1881
imp 1882 80
= 8 241
imp 615 173
imp 1885 80
imp 963 1886
imp 1887 80
imp 1888 80
imp 1884 1889
imp 1890 80
+ 464 103
+ 1892 1
= 1893 1743
imp 1894 80
imp 1891 1895
imp 1883 1896
imp 1875 1897
imp 1864 1898
imp 1846 1899
imp 1819 1900
imp 1792 1901
imp 1421 1902
imp 1585 1903
imp 763 1904
all 1905
all 1906
all 1907
= 151 769
imp 1909 80
all 1910
imp 1911 80
imp 1912 835
all 1913
all 1914
s 865
* 1916 5
s 1917
= 840 1918
imp 1919 80
all 1920
imp 1921 80
* 1 1918
+ 1923 619
= 17 1924
imp 1925 80
all 1926
imp 1927 80
imp 1928 80
imp 1922 1929
imp 1930 80
imp 1931 80
imp 1915 1932
imp 1933 80
imp 1934 80
imp 373 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1912 881
all 1944
all 1945
= 886 1918
imp 1947 80
all 1948
imp 1949 80
+ 1923 624
= 17 1951
imp 1952 80
all 1953
imp 1954 80
imp 1955 80
imp 1950 1956
imp 1957 80
imp 1958 80
imp 1946 1959
imp 1960 80
imp 1961 80
imp 373 1962
imp 1963 80
imp 1964 80
all 1965
imp 1966 80
imp 1967 80
all 1968
imp 1969 80
imp 1912 1605
all 1971
all 1972
= 1609 1918
imp 1974 80
all 1975
imp 1976 80
+ 1923 645
= 17 1978
imp 1979 80
all 1980
imp 1981 80
imp 1982 80
imp 1977 1983
imp 1984 80
imp 1985 80
imp 1973 1986
imp 1987 80
imp 1988 80
imp 373 1989
imp 1990 80
imp 1991 80
all 1992
imp 1993 80
imp 1994 80
all 1995
imp 1996 80
= 241 757
imp 911 1998
= 1230 357
imp 2000 80
all 2001
imp 2002 80
+ 925 378
= 2004 912
imp 2005 80
all 2006
imp 2007 80
imp 2008 80
imp 2003 2009
imp 2010 80
imp 918 2011
imp 2012 80
imp 1999 2013
imp 2014 80
+ 516 118
= 2016 516
* 516 118
= 2018 0
imp 613 615
imp 2020 80
imp 2019 2021
imp 2022 80
imp 2023 80
imp 2017 2024
imp 2025 80
= 951 464
imp 613 223
imp 2028 80
imp 954 2029
imp 2030 80
imp 2031 80
imp 2027 2032
imp 2033 80
= 8 378
imp 613 173
imp 2036 80
imp 963 2037
imp 2038 80
imp 2039 80
imp 2035 2040
imp 2041 80
+ 516 103
+ 2043 1
= 2044 973
imp 2045 80
imp 2042 2046
imp 2034 2047
imp 2026 2048
imp 2015 2049
imp 1997 2050
imp 1970 2051
imp 1943 2052
imp 1585 2053
imp 763 2054
imp 761 2055
all 2056
all 2057
all 2058
all 2059
= 912 0
imp 2061 80
v n19
= 151 2063
imp 2064 80
all 2065
imp 2066 80
* 5 764
s 2068
+ 2069 1
= 2070 384
imp 2071 80
all 2072
imp 2073 80
+ 389 2068
= 118 2075
imp 2076 80
all 2077
imp 2078 80
imp 2079 80
imp 2074 2080
imp 2081 80
imp 308 2082
imp 2067 2083
all 2084
all 2085
+ 1610 1
s 769
* 2088 5
s 2089
= 2087 2090
imp 2091 80
all 2092
imp 2093 80
* 1 2090
+ 2095 912
= 17 2096
imp 2097 80
all 2098
imp 2099 80
imp 2100 80
imp 2094 2101
imp 2102 80
imp 2103 80
imp 2086 2104
imp 2105 80
imp 2106 80
imp 373 2107
imp 2108 80
imp 2109 80
all 2110
imp 2111 80
imp 2112 80
all 2113
imp 2114 80
imp 2067 785
all 2116
all 2117
= 790 2090
imp 2119 80
all 2120
imp 2121 80
+ 2095 757
= 17 2123
imp 2124 80
all 2125
imp 2126 80
imp 2127 80
imp 2122 2128
imp 2129 80
imp 2130 80
imp 2118 2131
imp 2132 80
imp 2133 80
imp 373 2134
imp 2135 80
imp 2136 80
all 2137
imp 2138 80
imp 2139 80
all 2140
imp 2141 80
imp 2067 835
all 2143
all 2144
= 840 2090
imp 2146 80
all 2147
imp 2148 80
+ 2095 619
= 17 2150
imp 2151 80
all 2152
imp 2153 80
imp 2154 80
imp 2149 2155
imp 2156 80
imp 2157 80
imp 2145 2158
imp 2159 80
imp 2160 80
imp 373 2161
imp 2162 80
imp 2163 80
all 2164
imp 2165 80
imp 2166 80
all 2167
imp 2168 80
= 378 927
imp 911 2170
= 926 865
imp 2172 80
all 2173
imp 2174 80
imp 2175 80
imp 924 2176
imp 2177 80
imp 918 2178
imp 2179 80
imp 2171 2180
imp 2181 80
= 939 624
imp 2183 948
imp 2184 80
= 951 645
imp 2186 959
imp 2187 80
= 8 516
imp 2189 968
imp 2190 80
imp 2191 975
imp 2188 2192
imp 2185 2193
imp 2182 2194
imp 2169 2195
imp 2142 2196
imp 2115 2197
imp 761 2198
imp 759 2199
imp 2062 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
= 927 0
imp 2208 80
v n20
= 151 2210
imp 2211 80
all 2212
imp 2213 80
* 5 2063
s 2215
+ 2216 1
= 2217 384
imp 2218 80
all 2219
imp 2220 80
+ 389 2215
= 118 2222
imp 2223 80
all 2224
imp 2225 80
imp 2226 80
imp 2221 2227
imp 2228 80
imp 308 2229
imp 2214 2230
all 2231
all 2232
+ 1765 1
s 764
* 2235 5
s 2236
= 2234 2237
imp 2238 80
all 2239
imp 2240 80
* 1 2237
+ 2242 927
= 17 2243
imp 2244 80
all 2245
imp 2246 80
imp 2247 80
imp 2241 2248
imp 2249 80
imp 2250 80
imp 2233 2251
imp 2252 80
imp 2253 80
imp 373 2254
imp 2255 80
imp 2256 80
all 2257
imp 2258 80
imp 2259 80
all 2260
imp 2261 80
imp 2214 2083
all 2263
all 2264
= 2087 2237
imp 2266 80
all 2267
imp 2268 80
+ 2242 912
= 17 2270
imp 2271 80
all 2272
imp 2273 80
imp 2274 80
imp 2269 2275
imp 2276 80
imp 2277 80
imp 2265 2278
imp 2279 80
imp 2280 80
imp 373 2281
imp 2282 80
imp 2283 80
all 2284
imp 2285 80
imp 2286 80
all 2287
imp 2288 80
imp 2214 785
all 2290
all 2291
= 886 2237
imp 2293 80
all 2294
imp 2295 80
+ 2242 624
= 17 2297
imp 2298 80
all 2299
imp 2300 80
imp 2301 80
imp 2296 2302
imp 2303 80
imp 2304 80
imp 2292 2305
imp 2306 80
imp 2307 80
imp 373 2308
imp 2309 80
imp 2310 80
all 2311
imp 2312 80
imp 2313 80
all 2314
imp 2315 80
= 378 865
imp 911 2317
= 926 791
imp 2319 80
all 2320
imp 2321 80
imp 2322 80
imp 924 2323
imp 2324 80
imp 918 2325
imp 2326 80
imp 2318 2327
imp 2328 80
= 939 619
imp 2330 948
imp 2331 80
= 951 624
imp 2333 959
imp 2334 80
imp 2335 976
imp 2332 2336
imp 2329 2337
imp 2316 2338
imp 2289 2339
imp 2262 2340
imp 759 2341
imp 2062 2342
imp 2209 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
= 865 0
imp 2352 80
v n21
= 151 2354
imp 2355 80
all 2356
imp 2357 80
* 5 2210
s 2359
+ 2360 1
= 2361 384
imp 2362 80
all 2363
imp 2364 80
+ 389 2359
= 118 2366
imp 2367 80
all 2368
imp 2369 80
imp 2370 80
imp 2365 2371
imp 2372 80
imp 308 2373
imp 2358 2374
all 2375
all 2376
+ 1916 1
s 2063
* 2379 5
s 2380
= 2378 2381
imp 2382 80
all 2383
imp 2384 80
* 1 2381
+ 2386 865
= 17 2387
imp 2388 80
all 2389
imp 2390 80
imp 2391 80
imp 2385 2392
imp 2393 80
imp 2394 80
imp 2377 2395
imp 2396 80
imp 2397 80
imp 373 2398
imp 2399 80
imp 2400 80
all 2401
imp 2402 80
imp 2403 80
all 2404
imp 2405 80
imp 2358 2230
all 2407
all 2408
= 840 2381
imp 2410 80
all 2411
imp 2412 80
+ 2386 619
= 17 2414
imp 2415 80
all 2416
imp 2417 80
imp 2418 80
imp 2413 2419
imp 2420 80
imp 2421 80
imp 2409 2422
imp 2423 80
imp 2424 80
imp 373 2425
imp 2426 80
imp 2427 80
all 2428
imp 2429 80
imp 2430 80
all 2431
imp 2432 80
imp 2358 2083
all 2434
all 2435
= 886 2381
imp 2437 80
all 2438
imp 2439 80
+ 2386 624
= 17 2441
imp 2442 80
all 2443
imp 2444 80
imp 2445 80
imp 2440 2446
imp 2447 80
imp 2448 80
imp 2436 2449
imp 2450 80
imp 2451 80
imp 373 2452
imp 2453 80
imp 2454 80
all 2455
imp 2456 80
imp 2457 80
all 2458
imp 2459 80
= 378 791
imp 911 2461
= 926 769
imp 2463 80
all 2464
imp 2465 80
imp 2466 80
imp 924 2467
imp 2468 80
imp 918 2469
imp 2470 80
imp 2462 2471
imp 2472 80
= 939 757
imp 2474 948
imp 2475 80
imp 2476 977
imp 2473 2477
imp 2460 2478
imp 2433 2479
imp 2406 2480
imp 2062 2481
imp 2209 2482
imp 2353 2483
all 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
all 2491
= 791 0
imp 2493 80
v n22
= 151 2495
imp 2496 80
all 2497
imp 2498 80
* 5 2354
s 2500
+ 2501 1
= 2502 384
imp 2503 80
all 2504
imp 2505 80
+ 389 2500
= 118 2507
imp 2508 80
all 2509
imp 2510 80
imp 2511 80
imp 2506 2512
imp 2513 80
imp 308 2514
imp 2499 2515
all 2516
all 2517
s 2210
* 2519 5
s 2520
= 790 2521
imp 2522 80
all 2523
imp 2524 80
* 1 2521
+ 2526 757
= 17 2527
imp 2528 80
all 2529
imp 2530 80
imp 2531 80
imp 2525 2532
imp 2533 80
imp 2534 80
imp 2518 2535
imp 2536 80
imp 2537 80
imp 373 2538
imp 2539 80
imp 2540 80
all 2541
imp 2542 80
imp 2543 80
all 2544
imp 2545 80
imp 2499 2374
all 2547
all 2548
= 840 2521
imp 2550 80
all 2551
imp 2552 80
+ 2526 619
= 17 2554
imp 2555 80
all 2556
imp 2557 80
imp 2558 80
imp 2553 2559
imp 2560 80
imp 2561 80
imp 2549 2562
imp 2563 80
imp 2564 80
imp 373 2565
imp 2566 80
imp 2567 80
all 2568
imp 2569 80
imp 2570 80
all 2571
imp 2572 80
imp 2499 2230
all 2574
all 2575
= 886 2521
imp 2577 80
all 2578
imp 2579 80
+ 2526 624
= 17 2581
imp 2582 80
all 2583
imp 2584 80
imp 2585 80
imp 2580 2586
imp 2587 80
imp 2588 80
imp 2576 2589
imp 2590 80
imp 2591 80
imp 373 2592
imp 2593 80
imp 2594 80
all 2595
imp 2596 80
imp 2597 80
all 2598
imp 2599 80
= 378 769
imp 911 2601
= 926 764
imp 2603 80
all 2604
imp 2605 80
imp 2606 80
imp 924 2607
imp 2608 80
imp 918 2609
imp 2610 80
imp 2602 2611
imp 2612 80
imp 2613 978
imp 2600 2614
imp 2573 2615
imp 2546 2616
imp 2209 2617
imp 2353 2618
imp 2494 2619
all 2620
all 2621
all 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
= 769 0
imp 2630 80
v n23
= 151 2632
imp 2633 80
all 2634
imp 2635 80
* 5 2495
s 2637
+ 2638 1
= 2639 384
imp 2640 80
all 2641
imp 2642 80
+ 389 2637
= 118 2644
imp 2645 80
all 2646
imp 2647 80
imp 2648 80
imp 2643 2649
imp 2650 80
imp 308 2651
imp 2636 2652
all 2653
all 2654
s 2354
* 2656 5
s 2657
= 790 2658
imp 2659 80
all 2660
imp 2661 80
* 1 2658
+ 2663 757
= 17 2664
imp 2665 80
all 2666
imp 2667 80
imp 2668 80
imp 2662 2669
imp 2670 80
imp 2671 80
imp 2655 2672
imp 2673 80
imp 2674 80
imp 373 2675
imp 2676 80
imp 2677 80
all 2678
imp 2679 80
imp 2680 80
all 2681
imp 2682 80
imp 2636 2515
all 2684
all 2685
= 840 2658
imp 2687 80
all 2688
imp 2689 80
+ 2663 619
= 17 2691
imp 2692 80
all 2693
imp 2694 80
imp 2695 80
imp 2690 2696
imp 2697 80
imp 2698 80
imp 2686 2699
imp 2700 80
imp 2701 80
imp 373 2702
imp 2703 80
imp 2704 80
all 2705
imp 2706 80
imp 2707 80
all 2708
imp 2709 80
imp 2636 881
all 2711
all 2712
= 886 2658
imp 2714 80
all 2715
imp 2716 80
+ 2663 624
= 17 2718
imp 2719 80
all 2720
imp 2721 80
imp 2722 80
imp 2717 2723
imp 2724 80
imp 2725 80
imp 2713 2726
imp 2727 80
imp 2728 80
imp 373 2729
imp 2730 80
imp 2731 80
all 2732
imp 2733 80
imp 2734 80
all 2735
imp 2736 80
= 378 764
imp 911 2738
= 926 2063
imp 2740 80
all 2741
imp 2742 80
imp 2743 80
imp 924 2744
imp 2745 80
imp 918 2746
imp 2747 80
imp 2739 2748
imp 2749 80
imp 2750 978
imp 2737 2751
imp 2710 2752
imp 2683 2753
imp 763 2754
imp 2494 2755
imp 2631 2756
all 2757
all 2758
all 2759
all 2760
all 2761
all 2762
all 2763
all 2764
all 2765
all 2766
= 764 0
imp 2768 80
v n24
= 151 2770
imp 2771 80
all 2772
imp 2773 80
* 5 2632
s 2775
+ 2776 1
= 2777 384
imp 2778 80
all 2779
imp 2780 80
+ 389 2775
= 118 2782
imp 2783 80
all 2784
imp 2785 80
imp 2786 80
imp 2781 2787
imp 2788 80
imp 308 2789
imp 2774 2790
all 2791
all 2792
s 2495
* 2794 5
s 2795
= 790 2796
imp 2797 80
all 2798
imp 2799 80
* 1 2796
+ 2801 757
= 17 2802
imp 2803 80
all 2804
imp 2805 80
imp 2806 80
imp 2800 2807
imp 2808 80
imp 2809 80
imp 2793 2810
imp 2811 80
imp 2812 80
imp 373 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
imp 2818 80
all 2819
imp 2820 80
imp 2774 835
all 2822
all 2823
= 840 2796
imp 2825 80
all 2826
imp 2827 80
+ 2801 619
= 17 2829
imp 2830 80
all 2831
imp 2832 80
imp 2833 80
imp 2828 2834
imp 2835 80
imp 2836 80
imp 2824 2837
imp 2838 80
imp 2839 80
imp 373 2840
imp 2841 80
imp 2842 80
all 2843
imp 2844 80
imp 2845 80
all 2846
imp 2847 80
imp 2774 881
all 2849
all 2850
= 886 2796
imp 2852 80
all 2853
imp 2854 80
+ 2801 624
= 17 2856
imp 2857 80
all 2858
imp 2859 80
imp 2860 80
imp 2855 2861
imp 2862 80
imp 2863 80
imp 2851 2864
imp 2865 80
imp 2866 80
imp 373 2867
imp 2868 80
imp 2869 80
all 2870
imp 2871 80
imp 2872 80
all 2873
imp 2874 80
= 378 2063
imp 911 2876
= 926 2210
imp 2878 80
all 2879
imp 2880 80
imp 2881 80
imp 924 2882
imp 2883 80
imp 918 2884
imp 2885 80
imp 2877 2886
imp 2887 80
imp 2888 978
imp 2875 2889
imp 2848 2890
imp 2821 2891
imp 763 2892
imp 761 2893
imp 2769 2894
all 2895
all 2896
all 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
all 2905
v n25
= 151 2907
imp 2908 80
all 2909
imp 2910 80
imp 2911 785
all 2912
all 2913
s 2632
* 2915 5
s 2916
= 790 2917
imp 2918 80
all 2919
imp 2920 80
* 1 2917
+ 2922 757
= 17 2923
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
imp 2921 2928
imp 2929 80
imp 2930 80
imp 2914 2931
imp 2932 80
imp 2933 80
imp 373 2934
imp 2935 80
imp 2936 80
all 2937
imp 2938 80
imp 2939 80
all 2940
imp 2941 80
imp 2911 835
all 2943
all 2944
= 840 2917
imp 2946 80
all 2947
imp 2948 80
+ 2922 619
= 17 2950
imp 2951 80
all 2952
imp 2953 80
imp 2954 80
imp 2949 2955
imp 2956 80
imp 2957 80
imp 2945 2958
imp 2959 80
imp 2960 80
imp 373 2961
imp 2962 80
imp 2963 80
all 2964
imp 2965 80
imp 2966 80
all 2967
imp 2968 80
imp 2911 881
all 2970
all 2971
= 886 2917
imp 2973 80
all 2974
imp 2975 80
+ 2922 624
= 17 2977
imp 2978 80
all 2979
imp 2980 80
imp 2981 80
imp 2976 2982
imp 2983 80
imp 2984 80
imp 2972 2985
imp 2986 80
imp 2987 80
imp 373 2988
imp 2989 80
imp 2990 80
all 2991
imp 2992 80
imp 2993 80
all 2994
imp 2995 80
= 378 2210
imp 911 2997
= 926 2354
imp 2999 80
all 3000
imp 3001 80
imp 3002 80
imp 924 3003
imp 3004 80
imp 918 3005
imp 3006 80
imp 2998 3007
imp 3008 80
imp 3009 978
imp 2996 3010
imp 2969 3011
imp 2942 3012
imp 763 3013
imp 761 3014
imp 759 3015
all 3016
all 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
all 3027
spec 3028 378 1066
spec 2906 241 3029
spec 2767 118 3030
spec 2629 103 3031
spec 2492 17 3032
spec 2351 5 3033
spec 2207 1 3034
spec 990 103 3035
spec 2060 0 3036
spec 1908 17 3037
spec 1757 0 3038
spec 1583 5 3039
spec 1419 0 3040
mp 1255 3041 1066
mp 614 3042 1066
mp 616 3043 1066
mp 1254 3044 1066
mp 1210 3045 1066
mp 1183 3046 1066
mp 1095 3047 1066
add0 103
law 3049
mp 1142 1066 3050
mul0 103
law 3052
mp 1144 1066 3053
refl 0
law 3055
intro 3056
mp 1125 3054 3057
intro 3058
mp 1146 3051 3059
intro 3060
mp 1149 3048 3061
add0 17
law 3063
mp 1133 1066 3064
mul0 17
law 3066
mp 1135 1066 3067
mp 1125 3068 3057
intro 3069
mp 1137 3065 3070
intro 3071
mp 1140 3062 3072
add0 5
law 3074
mp 1121 1066 3075
mul0 5
law 3077
mp 1123 1066 3078
mp 1125 3079 3057
intro 3080
mp 1128 3076 3081
intro 3082
mp 1131 3073 3083
+ 1405 0
= 3085 1
= 1405 1
= 1 1407
= 1407 1
+ 0 5
spec 3 5 1066
= 1407 42
add0 0
law 3093
refl 1118
law 3095
subst 3092 1117 0 3094 3096
subst 3089 3090 5 3091 3097
subst 3088 1118 5 3098 3096
subst 3087 5 1118 3099 1066
+ 17 103
= 1 1405
+ 1 118
= 119 3103
spec 15 103 1066
spec 3104 17 3105
refl 951
law 3107
subst 3102 951 3101 3106 3108
+ 3101 0
add0 3101
law 3111
+ 1 0
= 3085 3113
refl 1116
law 3115
subst 3114 951 3101 3106 3116
subst 3086 3110 3101 3112 3117
subst 3086 3101 951 3109 3118
subst 3086 951 1118 3100 3119
mp 1119 3084 3120
mp 80 1066 3121
intro 3122
gen 3123
mp 1097 1115 3124
intro 3125
dne 3126
intro 3127
intro 3128
intro 3129
intro 3130
intro 3131
intro 3132
intro 3133
gen 3134
gen 3135
gen 3136
gen 3137
gen 3138
gen 3139
intro 3140
gen 3141
mp 1065 1077 3142
intro 3143
= 1007 118
imp 3145 80
imp 1006 3146
imp 3147 80
imp 3148 80
all 3149
imp 3150 80
imp 3151 80
all 3152
imp 3153 80
imp 206 3154
spec 1019 5 1066
spec 3155 1 3156
= 0 1
imp 3158 80
imp 3159 206
imp 88 3160
spec 192 0 1066
spec 3161 1 3162
spec 88 1 1066
mp 88 3163 3164
subst 173 0 1 1066 3056
mp 173 1066 3166
intro 3167
mp 3159 3165 3168
mp 206 3157 3169
imp 1039 80
all 3171
imp 3172 80
= 1 118
imp 617 3174
= 198 118
imp 3176 80
all 3177
imp 3178 80
= 7 118
imp 3180 80
all 3181
imp 3182 80
* 118 1
+ 3184 5
= 3185 241
imp 3186 80
all 3187
imp 3188 80
imp 3189 80
imp 3183 3190
imp 3191 80
imp 3179 3192
imp 3193 80
imp 3175 3194
imp 3195 80
imp 3196 80
all 3197
imp 3198 80
spec 3197 1 1066
+ 953 1
= 3201 118
imp 3202 80
imp 3183 3203
imp 3204 80
imp 3205 3196
= 7 241
imp 3207 80
all 3208
imp 3209 80
* 118 5
+ 3211 1
= 3212 241
imp 3213 80
imp 3210 3214
imp 3215 80
= 1 241
imp 615 3217
= 198 241
imp 3219 80
all 3220
imp 3221 80
* 241 1
+ 3223 5
= 3224 378
imp 3225 80
all 3226
imp 3227 80
imp 3228 80
imp 3210 3229
imp 3230 80
imp 3222 3231
imp 3232 80
imp 3218 3233
imp 3234 80
imp 3216 3235
all 3236
= 1007 378
imp 3238 80
imp 1006 3239
imp 3240 80
= 1 378
imp 223 3242
= 1028 464
imp 3244 80
all 3245
imp 3246 80
imp 3247 80
imp 1006 3248
imp 3249 80
imp 1026 3250
imp 3251 80
imp 3243 3252
imp 3253 80
imp 3241 3254
all 3255
all 3256
spec 1043 103 1066
spec 3257 17 3258
spec 3237 5 3259
spec 3206 1 3260
mp 1011 3261 1066
mp 1039 3200 3262
intro 3263
mp 3199 1066 3264
intro 3265
gen 3266
mp 1013 1066 3267
intro 3268
dne 3269
mp 3173 1066 3270
intro 3271
gen 3272
mp 1016 3170 3273
intro 3274
dne 3275
mp 1061 1066 3276
intro 3277
= 5 5
imp 173 3279
+ 56 17
= 3281 17
imp 3282 80
all 3283
imp 3284 80
imp 3285 80
imp 168 3286
imp 3287 80
imp 206 3288
imp 3289 80
imp 3280 3290
imp 3291 80
spec 1059 5 1066
refl 5
law 3294
intro 3295
mp 3280 1066 3296
imp 206 3159
spec 171 0 1066
spec 3298 1 3299
mp 206 3300 1066
= 1 5
refl 1
law 3303
subst 3302 1 0 1066 3304
mp 3158 3301 3305
intro 3306
dne 3307
intro 3308
mp 3289 3297 3309
intro 3310
mp 3292 3293 3311
intro 3312
mp 1061 1066 3313
intro 3314
mp 174 3278 3315
intro 3316
dne 3317
gen 3318
gen 3319
mp 1063 3144 3320
intro 3321
= 0 17
spec 3298 17 3299
= 198 150
imp 3325 80
all 3326
imp 3327 80
imp 168 206
imp 3328 3329
imp 99 206
imp 202 3331
all 3332
spec 116 51 1066
spec 3333 175 3334
spec 3330 17 3335
imp 88 434
spec 157 0 1066
spec 3337 1 3338
mp 88 3339 3164
mp 434 3336 3340
mp 1006 1066 1066
intro 3342
intro 3343
mp 1010 1066 3344
intro 3345
dne 3346
mp 1006 3341 3347
mp 1026 3324 3348
refl 17
law 3350
subst 1021 17 0 1066 3351
mp 3323 3349 3352
intro 3353
dne 3354
intro 3355
mp 1022 1066 3356
mp 1006 1066 3347
spec 1030 5 1066
mp 1008 1066 1066
intro 3360
intro 3361
mp 1010 1066 3362
intro 3363
dne 3364
mp 1008 3359 3365
intro 3366
mp 1032 3358 3367
intro 3368
intro 3369
mp 1036 3357 3370
intro 3371
intro 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 1044 3322 3377
intro 3378
spec 1001 1 1066
mp 206 3380 1066
+ 139 1
= 3382 118
imp 3383 80
imp 3183 3384
imp 3385 80
imp 3386 80
all 3387
imp 3388 80
imp 3389 80
all 3390
imp 3391 80
= 1007 241
imp 3393 80
imp 1006 3394
imp 3395 80
imp 3396 80
all 3397
imp 3398 80
imp 3399 80
all 3400
imp 3401 80
subst 1045 5 175 1066 3295
= 7 150
imp 3404 80
all 3405
imp 3406 80
* 150 1
+ 3408 5
= 3409 118
imp 3410 80
all 3411
imp 3412 80
imp 3413 80
imp 3407 3414
imp 3415 80
imp 3416 80
all 3417
spec 446 1 1066
spec 445 17 3419
= 7 239
imp 3421 80
all 3422
imp 3423 80
* 262 5
+ 3425 1
= 3426 241
imp 3427 80
imp 3424 3428
imp 3429 80
imp 3430 80
all 3431
imp 3432 80
imp 3433 80
all 3434
imp 3435 80
= 7 242
imp 3437 80
all 3438
imp 3439 80
+ 247 1
= 3441 378
imp 3442 80
imp 3440 3443
imp 3444 80
imp 3445 80
all 3446
imp 3447 80
imp 3448 80
all 3449
imp 3450 80
spec 3449 1 1066
imp 266 3411
imp 3453 80
spec 3431 5 1066
mp 266 1066 1066
mp 3410 3456 1066
intro 3457
mp 3454 3455 3458
intro 3459
mp 3433 3452 3460
intro 3461
mp 3451 1066 3462
intro 3463
gen 3464
mp 3412 1066 3465
intro 3466
dne 3467
intro 3468
mp 3413 1066 1066
intro 3470
intro 3471
mp 3415 1066 3472
intro 3473
dne 3474
mp 3413 3469 3475
intro 3476
mp 3407 1066 1066
intro 3478
intro 3479
mp 3415 1066 3480
intro 3481
dne 3482
mp 3407 3477 3483
intro 3484
mp 3416 3485 1066
mp 3436 1066 3486
intro 3487
gen 3488
mp 3418 3420 3489
intro 3490
dne 3491
subst 3402 175 5 3403 3492
mp 3392 1066 3493
intro 3494
gen 3495
mp 178 3381 3496
intro 3497
dne 3498
intro 3499
gen 3500
gen 3501
mp 1020 3379 3502
intro 3503
spec 180 1 1066
mp 174 3505 3307
intro 3506
gen 3507
mp 1002 3504 3508
intro 3509
= 241 645
imp 3511 616
imp 3512 80
imp 3513 80
= 118 645
imp 3515 80
imp 613 3516
imp 3517 80
imp 3514 3518
= 103 516
imp 223 80
imp 3520 3521
imp 3522 80
imp 3523 80
= 17 516
imp 3525 80
imp 617 3526
imp 3527 80
imp 3524 3528
= 5 464
imp 3530 174
imp 3531 80
imp 3532 80
imp 1078 80
imp 218 3534
imp 3535 80
imp 3533 3536
+ 645 516
= 3538 464
= 402 2090
imp 3540 80
all 3541
imp 3542 80
+ 2095 103
= 17 3544
imp 3545 80
all 3546
imp 3547 80
imp 3548 80
imp 3543 3549
imp 3550 80
imp 3551 80
imp 2145 3552
imp 3553 80
imp 3554 80
imp 373 3555
imp 3556 80
imp 3557 80
all 3558
imp 3559 80
imp 3560 80
all 3561
imp 3562 80
+ 624 645
= 3564 1
imp 3565 80
imp 3563 3566
imp 2142 3567
imp 2115 3568
imp 761 3569
imp 759 3570
imp 2062 3571
= 240 2237
imp 3573 80
all 3574
imp 3575 80
+ 2242 118
= 17 3577
imp 3578 80
all 3579
imp 3580 80
imp 3581 80
imp 3576 3582
imp 3583 80
imp 3584 80
imp 2265 3585
imp 3586 80
imp 3587 80
imp 373 3588
imp 3589 80
imp 3590 80
all 3591
imp 3592 80
imp 3593 80
all 3594
imp 3595 80
= 402 2237
imp 3597 80
all 3598
imp 3599 80
+ 2242 103
= 17 3601
imp 3602 80
all 3603
imp 3604 80
imp 3605 80
imp 3600 3606
imp 3607 80
imp 3608 80
imp 2292 3609
imp 3610 80
imp 3611 80
imp 373 3612
imp 3613 80
imp 3614 80
all 3615
imp 3616 80
imp 3617 80
all 3618
imp 3619 80
+ 619 5
= 3621 1
imp 3622 80
imp 3620 3623
imp 3596 3624
imp 2262 3625
imp 759 3626
imp 2062 3627
imp 2209 3628
all 3629
= 644 2381
imp 3631 80
all 3632
imp 3633 80
+ 2386 241
= 17 3635
imp 3636 80
all 3637
imp 3638 80
imp 3639 80
imp 3634 3640
imp 3641 80
imp 3642 80
imp 2377 3643
imp 3644 80
imp 3645 80
imp 373 3646
imp 3647 80
imp 3648 80
all 3649
imp 3650 80
imp 3651 80
all 3652
imp 3653 80
= 240 2381
imp 3655 80
all 3656
imp 3657 80
+ 2386 118
= 17 3659
imp 3660 80
all 3661
imp 3662 80
imp 3663 80
imp 3658 3664
imp 3665 80
imp 3666 80
imp 2409 3667
imp 3668 80
imp 3669 80
imp 373 3670
imp 3671 80
imp 3672 80
all 3673
imp 3674 80
imp 3675 80
all 3676
imp 3677 80
= 402 2381
imp 3679 80
all 3680
imp 3681 80
+ 2386 103
= 17 3683
imp 3684 80
all 3685
imp 3686 80
imp 3687 80
imp 3682 3688
imp 3689 80
imp 3690 80
imp 2436 3691
imp 3692 80
imp 3693 80
imp 373 3694
imp 3695 80
imp 3696 80
all 3697
imp 3698 80
imp 3699 80
all 3700
imp 3701 80
imp 3702 744
imp 3678 3703
imp 3654 3704
imp 2062 3705
imp 2209 3706
imp 2353 3707
all 3708
all 3709
= 644 2521
imp 3711 80
all 3712
imp 3713 80
+ 2526 241
= 17 3715
imp 3716 80
all 3717
imp 3718 80
imp 3719 80
imp 3714 3720
imp 3721 80
imp 3722 80
imp 2518 3723
imp 3724 80
imp 3725 80
imp 373 3726
imp 3727 80
imp 3728 80
all 3729
imp 3730 80
imp 3731 80
all 3732
imp 3733 80
= 240 2521
imp 3735 80
all 3736
imp 3737 80
+ 2526 118
= 17 3739
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
imp 3738 3744
imp 3745 80
imp 3746 80
imp 2549 3747
imp 3748 80
imp 3749 80
imp 373 3750
imp 3751 80
imp 3752 80
all 3753
imp 3754 80
imp 3755 80
all 3756
imp 3757 80
imp 2499 532
all 3759
all 3760
= 402 2521
imp 3762 80
all 3763
imp 3764 80
+ 2526 103
= 17 3766
imp 3767 80
all 3768
imp 3769 80
imp 3770 80
imp 3765 3771
imp 3772 80
imp 3773 80
imp 3761 3774
imp 3775 80
imp 3776 80
imp 373 3777
imp 3778 80
imp 3779 80
all 3780
imp 3781 80
imp 3782 80
all 3783
imp 3784 80
imp 3785 744
imp 3758 3786
imp 3734 3787
imp 618 3788
imp 2353 3789
imp 2494 3790
all 3791
all 3792
all 3793
= 644 2658
imp 3795 80
all 3796
imp 3797 80
+ 2663 241
= 17 3799
imp 3800 80
all 3801
imp 3802 80
imp 3803 80
imp 3798 3804
imp 3805 80
imp 3806 80
imp 2655 3807
imp 3808 80
imp 3809 80
imp 373 3810
imp 3811 80
imp 3812 80
all 3813
imp 3814 80
imp 3815 80
all 3816
imp 3817 80
imp 2636 689
all 3819
all 3820
= 240 2658
imp 3822 80
all 3823
imp 3824 80
+ 2663 118
= 17 3826
imp 3827 80
all 3828
imp 3829 80
imp 3830 80
imp 3825 3831
imp 3832 80
imp 3833 80
imp 3821 3834
imp 3835 80
imp 3836 80
imp 373 3837
imp 3838 80
imp 3839 80
all 3840
imp 3841 80
imp 3842 80
all 3843
imp 3844 80
imp 2636 532
all 3846
all 3847
= 402 2658
imp 3849 80
all 3850
imp 3851 80
+ 2663 103
= 17 3853
imp 3854 80
all 3855
imp 3856 80
imp 3857 80
imp 3852 3858
imp 3859 80
imp 3860 80
imp 3848 3861
imp 3862 80
imp 3863 80
imp 373 3864
imp 3865 80
imp 3866 80
all 3867
imp 3868 80
imp 3869 80
all 3870
imp 3871 80
imp 3872 744
imp 3845 3873
imp 3818 3874
imp 618 3875
imp 616 3876
imp 2631 3877
all 3878
all 3879
all 3880
all 3881
imp 2774 640
all 3883
all 3884
= 644 2796
imp 3886 80
all 3887
imp 3888 80
+ 2801 241
= 17 3890
imp 3891 80
all 3892
imp 3893 80
imp 3894 80
imp 3889 3895
imp 3896 80
imp 3897 80
imp 3885 3898
imp 3899 80
imp 3900 80
imp 373 3901
imp 3902 80
imp 3903 80
all 3904
imp 3905 80
imp 3906 80
all 3907
imp 3908 80
imp 2774 689
all 3910
all 3911
= 240 2796
imp 3913 80
all 3914
imp 3915 80
+ 2801 118
= 17 3917
imp 3918 80
all 3919
imp 3920 80
imp 3921 80
imp 3916 3922
imp 3923 80
imp 3924 80
imp 3912 3925
imp 3926 80
imp 3927 80
imp 373 3928
imp 3929 80
imp 3930 80
all 3931
imp 3932 80
imp 3933 80
all 3934
imp 3935 80
imp 2774 532
all 3937
all 3938
= 402 2796
imp 3940 80
all 3941
imp 3942 80
+ 2801 103
= 17 3944
imp 3945 80
all 3946
imp 3947 80
imp 3948 80
imp 3943 3949
imp 3950 80
imp 3951 80
imp 3939 3952
imp 3953 80
imp 3954 80
imp 373 3955
imp 3956 80
imp 3957 80
all 3958
imp 3959 80
imp 3960 80
all 3961
imp 3962 80
imp 3963 744
imp 3936 3964
imp 3909 3965
imp 618 3966
imp 616 3967
imp 614 3968
all 3969
all 3970
all 3971
all 3972
all 3973
spec 3974 757 1066
spec 3882 619 3975
spec 3794 624 3976
spec 3710 645 3977
spec 3630 516 3978
spec 3572 464 3979
mp 759 3980 1066
mp 761 3981 1066
mp 763 3982 1066
mp 819 3983 1066
mp 864 3984 1066
mp 910 3985 1066
= 516 1
+ 378 118
+ 3988 5
= 3989 1
+ 1 103
+ 3991 17
= 3992 3564
refl 118
law 3994
subst 3217 118 645 1066 3995
+ 624 1
+ 3997 17
= 3998 3564
subst 1021 17 516 1066 3351
+ 3564 1
= 4001 3564
subst 1045 5 0 1066 3295
+ 3564 0
= 4004 1
+ 516 645
= 1 3564
+ 1 624
= 3997 4008
spec 15 645 1066
spec 4009 516 4010
refl 3538
law 4012
subst 4007 3538 4006 4011 4013
+ 4006 0
add0 4006
law 4016
= 4004 3113
+ 3538 0
refl 4019
law 4020
subst 4018 3538 4006 4011 4021
subst 4005 4015 4006 4017 4022
subst 4005 4006 3538 4014 4023
subst 4002 0 5 4003 4024
subst 3999 516 17 4000 4025
subst 3993 645 118 3996 4026
subst 3990 973 3538 4027 1066
= 1 3989
+ 3103 5
= 4030 516
refl 241
law 4032
subst 3242 241 0 1066 4033
+ 2 5
= 4035 516
refl 103
law 4037
subst 3174 103 0 1066 4038
+ 1117 1
= 4040 516
subst 3302 1 464 1066 3304
+ 1117 516
= 4043 1
+ 0 464
spec 3 464 1066
+ 1 516
= 4043 4047
+ 1117 464
refl 4049
law 4050
subst 4048 1117 0 3094 4051
subst 4044 4045 464 4046 4052
subst 4041 464 1 4042 4053
subst 4036 0 103 4039 4054
subst 4031 0 241 4034 4055
refl 972
law 4057
subst 4029 972 464 4056 4058
subst 3987 972 3538 4028 4059
refl 464
law 4061
subst 1098 464 3538 4060 4062
mp 3539 3986 4063
intro 4064
mp 1078 1066 1066
intro 4066
intro 4067
mp 3535 1066 4068
intro 4069
dne 4070
mp 1078 4065 4071
intro 4072
mp 218 1066 1066
intro 4074
intro 4075
mp 3535 1066 4076
intro 4077
dne 4078
mp 218 4073 4079
intro 4080
mp 3533 1066 1066
mp 3536 4081 4082
mp 80 1066 4083
intro 4084
= 198 0
imp 4086 80
all 4087
imp 4088 80
spec 163 0 1066
= 3997 0
imp 4091 80
all 4092
imp 4093 80
= 198 624
imp 4095 80
all 4096
imp 4097 80
= 198 619
imp 4099 80
all 4100
imp 4101 80
+ 619 1
= 4103 5
imp 4104 80
all 4105
imp 4106 80
imp 4107 206
imp 4102 4108
spec 3333 645 3334
spec 4109 0 4110
imp 2086 3552
imp 4112 80
imp 4113 80
imp 373 4114
imp 4115 80
imp 4116 80
all 4117
imp 4118 80
imp 4119 80
all 4120
imp 4121 80
imp 4122 206
imp 578 2230
all 4124
all 4125
imp 4126 596
imp 4127 80
imp 4128 80
imp 373 4129
imp 4130 80
imp 4131 80
all 4132
imp 4133 80
imp 4134 80
all 4135
imp 4136 80
imp 4137 206
all 4138
= 198 912
imp 4140 80
all 4141
imp 4142 80
spec 611 757 1066
= 0 757
imp 4145 80
= 2 912
imp 4147 80
all 4148
imp 4149 80
spec 3161 757 3162
spec 88 757 1066
mp 4150 4151 4152
subst 173 0 757 1066 3056
mp 758 1066 4154
intro 4155
mp 4146 4153 4156
mp 4143 4144 4157
spec 4139 912 4158
spec 4123 645 4159
mp 819 4160 1066
mp 4098 4111 4161
+ 3564 516
+ 4163 1
= 4164 0
imp 4165 80
all 4166
imp 4167 80
= 3997 4163
imp 4169 80
all 4170
imp 4171 80
+ 619 624
+ 4173 645
= 4103 4174
imp 4175 80
all 4176
imp 4177 80
+ 4174 1
= 4179 5
imp 4180 80
all 4181
imp 4182 80
imp 4183 4107
imp 4178 4184
+ 757 1
= 4186 17
imp 4187 80
all 4188
imp 4189 80
= 4186 5
imp 4191 80
all 4192
imp 4193 80
imp 99 4194
imp 4190 4195
all 4196
+ 3538 464
spec 116 645 1066
spec 4197 4198 4199
spec 4185 0 4200
+ 516 464
+ 645 4202
= 4203 4198
spec 4170 4202 1066
+ 624 3538
= 4206 1
+ 464 4006
= 1 4163
= 4163 1
+ 4006 464
+ 645 624
+ 4212 516
= 4213 1
+ 464 645
+ 516 4215
+ 516 1
+ 645 4217
+ 645 1
+ 516 4219
= 4218 4220
+ 624 8
+ 5 3997
= 4222 4223
all 4224
spec 34 516 1066
spec 4225 464 4226
spec 4221 645 4227
+ 645 464
+ 516 4229
+ 624 516
+ 645 4231
= 4232 4219
spec 4009 464 4010
refl 4230
law 4235
subst 4233 4229 4215 4234 4236
+ 4212 1
+ 645 3997
= 4238 4239
+ 624 5
+ 4241 1
= 4242 4222
all 4243
spec 23 516 1066
spec 4244 645 4245
spec 4240 464 4246
subst 4214 4230 4216 4237 4247
subst 4214 4216 4208 4228 4248
= 4163 4047
refl 4198
law 4251
subst 4250 3538 4006 4011 4252
subst 4210 4211 4208 4249 4253
subst 4209 4198 4208 4254 4252
+ 464 516
+ 645 4256
+ 624 4006
= 4258 1
+ 464 3538
+ 516 3564
= 4261 4217
refl 4260
law 4263
subst 4262 3538 4006 4011 4264
+ 624 4217
+ 516 3997
= 4266 4267
+ 619 8
+ 5 4103
= 4269 4270
all 4271
spec 34 645 1066
spec 4272 464 4273
spec 4268 516 4274
subst 4259 4260 4208 4265 4275
= 4206 3997
+ 1 645
= 4219 4278
spec 15 516 1066
spec 4279 464 4280
refl 4203
law 4282
subst 4277 4202 4256 4281 4283
subst 4207 4257 4208 4276 4284
subst 4207 4208 4198 4255 4285
mp 4204 4205 4286
intro 4287
mp 4172 4201 4288
= 4198 0
imp 4210 4183
spec 101 4198 1066
spec 4291 0 4292
= 3992 4163
= 3998 4163
= 4001 4163
subst 1045 5 464 1066 3295
subst 4296 464 5 4297 4252
subst 4295 516 17 4000 4298
subst 4294 645 118 3996 4299
subst 3990 973 4198 4300 1066
= 4030 0
= 4035 0
= 4040 0
+ 1117 0
= 4305 1
= 4305 3113
refl 4305
law 4308
subst 4307 1117 0 3094 4309
subst 4306 1117 0 3094 4310
subst 4304 0 1 3305 4311
subst 4303 0 103 4039 4312
subst 4302 0 241 4034 4313
subst 4029 972 0 4314 4058
subst 3158 972 4198 4301 4315
subst 173 0 4198 4316 3056
mp 4290 4293 4317
mp 4168 4289 4318
mp 4094 4162 4319
mp 4089 4090 4320
intro 4321
mp 173 1066 1066
intro 4323
intro 4324
mp 3531 1066 4325
intro 4326
dne 4327
mp 173 4322 4328
intro 4329
mp 3530 1066 1066
intro 4331
intro 4332
mp 3531 1066 4333
intro 4334
dne 4335
mp 3530 4330 4336
intro 4337
mp 3532 4338 1066
mp 80 1066 4339
intro 4340
mp 3533 4085 4341
intro 4342
dne 4343
intro 4344
= 126 1
= 139 0
= 103 1
imp 4348 219
imp 4349 80
imp 4350 80
imp 617 169
imp 4352 80
imp 4351 4353
imp 4347 4354
imp 4346 4355
all 4356
spec 230 5 1066
spec 4357 1 4358
spec 228 464 4359
mp 962 4360 1066
mp 963 4361 1066
mp 3537 4345 4362
intro 4363
mp 3525 1066 1066
intro 4365
intro 4366
mp 3527 1066 4367
intro 4368
dne 4369
mp 3525 4364 4370
intro 4371
mp 617 1066 1066
intro 4373
intro 4374
mp 3527 1066 4375
intro 4376
dne 4377
mp 617 4372 4378
intro 4379
mp 3524 1066 1066
mp 3528 4380 4381
mp 80 1066 4382
intro 4383
= 4202 645
= 3538 1
imp 4386 80
imp 4122 4387
imp 2169 4388
imp 2142 4389
imp 2062 4390
imp 761 4391
imp 759 4392
imp 2292 3585
imp 4394 80
imp 4395 80
imp 373 4396
imp 4397 80
imp 4398 80
all 4399
imp 4400 80
imp 4401 80
all 4402
imp 4403 80
imp 2233 3609
imp 4405 80
imp 4406 80
imp 373 4407
imp 4408 80
imp 4409 80
all 4410
imp 4411 80
imp 4412 80
all 4413
imp 4414 80
= 4241 1
imp 4416 80
imp 4415 4417
imp 4404 4418
imp 2289 4419
imp 2209 4420
imp 759 4421
imp 2062 4422
all 4423
imp 2409 3643
imp 4425 80
imp 4426 80
imp 373 4427
imp 4428 80
imp 4429 80
all 4430
imp 4431 80
imp 4432 80
all 4433
imp 4434 80
imp 2436 3667
imp 4436 80
imp 4437 80
imp 373 4438
imp 4439 80
imp 4440 80
all 4441
imp 4442 80
imp 4443 80
all 4444
imp 4445 80
imp 2377 3691
imp 4447 80
imp 4448 80
imp 373 4449
imp 4450 80
imp 4451 80
all 4452
imp 4453 80
imp 4454 80
all 4455
imp 4456 80
imp 4457 744
imp 4446 4458
imp 4435 4459
imp 2353 4460
imp 2062 4461
imp 2209 4462
all 4463
all 4464
imp 2549 3723
imp 4466 80
imp 4467 80
imp 373 4468
imp 4469 80
imp 4470 80
all 4471
imp 4472 80
imp 4473 80
all 4474
imp 4475 80
imp 2576 3747
imp 4477 80
imp 4478 80
imp 373 4479
imp 4480 80
imp 4481 80
all 4482
imp 4483 80
imp 4484 80
all 4485
imp 4486 80
imp 4487 3786
imp 4476 4488
imp 618 4489
imp 2209 4490
imp 2353 4491
all 4492
all 4493
all 4494
imp 2686 3807
imp 4496 80
imp 4497 80
imp 373 4498
imp 4499 80
imp 4500 80
all 4501
imp 4502 80
imp 4503 80
all 4504
imp 4505 80
imp 4506 3874
imp 618 4507
imp 616 4508
imp 2494 4509
all 4510
all 4511
all 4512
all 4513
spec 3974 619 1066
spec 4514 624 4515
spec 4495 757 4516
spec 4465 516 4517
spec 4424 464 4518
spec 4393 645 4519
mp 761 4520 1066
mp 763 4521 1066
mp 759 4522 1066
mp 864 4523 1066
mp 910 4524 1066
mp 819 4525 1066
= 3992 624
= 3998 624
+ 624 0
+ 4529 1
= 4530 624
+ 4529 0
= 4532 1
+ 645 0
add0 645
law 4535
= 4532 3113
+ 4534 0
refl 4538
law 4539
subst 4537 4534 645 4536 4540
subst 4533 4534 645 4536 4541
subst 4531 0 5 4003 4542
subst 4528 0 17 3352 4543
subst 4527 645 118 3996 4544
subst 3990 973 645 4545 1066
= 4030 3538
= 4035 3538
subst 3174 103 516 1066 4038
+ 0 645
+ 4550 1
= 4551 3538
+ 4550 516
= 4553 1
= 1 3538
refl 4202
law 4556
subst 4555 4202 4256 4281 4557
= 4553 4047
+ 0 516
spec 3 516 1066
+ 4560 464
refl 4562
law 4563
subst 4559 4560 516 4561 4564
subst 4554 4202 4256 4281 4565
subst 4554 4256 4202 4558 4566
subst 4552 464 1 4042 4567
subst 4548 516 103 4549 4568
subst 4547 0 241 4034 4569
subst 4029 972 4202 4570 4058
subst 4386 972 645 4546 4571
mp 4385 4526 4572
intro 4573
mp 1078 4574 4071
intro 4575
mp 218 4576 4079
intro 4577
mp 3536 4578 4082
mp 80 1066 4579
intro 4580
= 4229 516
imp 2118 3552
imp 4583 80
imp 4584 80
imp 373 4585
imp 4586 80
imp 4587 80
all 4588
imp 4589 80
imp 4590 80
all 4591
imp 4592 80
= 4231 1
imp 4594 80
imp 4593 4595
imp 2169 4596
imp 2115 4597
imp 759 4598
imp 761 4599
imp 2062 4600
imp 2265 3609
imp 4602 80
imp 4603 80
imp 373 4604
imp 4605 80
imp 4606 80
all 4607
imp 4608 80
imp 4609 80
all 4610
imp 4611 80
imp 4612 3623
imp 4404 4613
imp 2262 4614
imp 2062 4615
imp 759 4616
imp 2209 4617
all 4618
imp 2409 3691
imp 4620 80
imp 4621 80
imp 373 4622
imp 4623 80
imp 4624 80
all 4625
imp 4626 80
imp 4627 80
all 4628
imp 4629 80
imp 4630 744
imp 4446 4631
imp 3654 4632
imp 2209 4633
imp 2062 4634
imp 2353 4635
all 4636
all 4637
imp 3734 4488
imp 618 4639
imp 2209 4640
imp 2494 4641
all 4642
all 4643
all 4644
spec 3882 624 3975
spec 4645 619 4646
spec 4638 645 4647
spec 4619 464 4648
spec 4601 516 4649
mp 759 4650 1066
mp 763 4651 1066
mp 761 4652 1066
mp 819 4653 1066
mp 910 4654 1066
mp 864 4655 1066
= 1 645
= 645 1
= 3992 4231
= 3998 4231
= 4530 4231
+ 4529 516
= 4662 1
= 1 4231
refl 4229
law 4665
subst 4664 4229 4215 4234 4666
= 4662 4047
+ 4534 464
refl 4669
law 4670
subst 4668 4534 645 4536 4671
subst 4663 4229 4215 4234 4672
subst 4663 4215 4229 4667 4673
subst 4661 464 5 4297 4674
subst 4660 0 17 3352 4675
subst 4659 645 118 3996 4676
subst 3990 973 4229 4677 1066
= 4030 645
= 4035 645
= 4551 645
+ 4550 0
= 4682 1
+ 516 0
add0 516
law 4685
= 4682 3113
+ 4560 0
refl 4688
law 4689
subst 4687 4560 516 4561 4690
subst 4683 4684 516 4686 4691
subst 4681 0 1 3305 4692
subst 4680 516 103 4549 4693
subst 4679 0 241 4034 4694
subst 4029 972 516 4695 4058
subst 4658 972 4229 4678 4696
refl 516
law 4698
subst 4657 516 4229 4697 4699
mp 4582 4656 4700
intro 4701
mp 173 4702 4328
intro 4703
mp 3530 4704 4336
intro 4705
mp 3532 4706 1066
mp 80 1066 4707
intro 4708
mp 3533 4581 4709
intro 4710
dne 4711
intro 4712
mp 3537 4713 4362
intro 4714
mp 223 1066 1066
intro 4716
intro 4717
mp 3522 1066 4718
intro 4719
dne 4720
mp 223 4715 4721
intro 4722
mp 3520 1066 1066
intro 4724
intro 4725
mp 3522 1066 4726
intro 4727
dne 4728
mp 3520 4723 4729
intro 4730
mp 3523 4731 1066
mp 80 1066 4732
intro 4733
mp 3524 4384 4734
intro 4735
dne 4736
intro 4737
* 118 103
= 4739 0
= 118 1
imp 4741 618
imp 4742 80
imp 4743 80
imp 4348 80
imp 615 4745
imp 4746 80
imp 4744 4747
imp 4740 4748
imp 3087 4749
+ 241 5
= 4751 1
* 241 5
= 4753 0
= 241 1
imp 4755 219
imp 4756 80
imp 4757 80
imp 613 169
imp 4759 80
imp 4758 4760
imp 4754 4761
imp 4752 4762
all 4763
spec 230 103 1066
spec 4764 17 4765
spec 4750 516 4766
mp 952 4767 1066
mp 954 4768 1066
mp 3529 4738 4769
intro 4770
mp 3515 1066 1066
intro 4772
intro 4773
mp 3517 1066 4774
intro 4775
dne 4776
mp 3515 4771 4777
intro 4778
mp 613 1066 1066
intro 4780
intro 4781
mp 3517 1066 4782
intro 4783
dne 4784
mp 613 4779 4785
intro 4786
mp 3514 1066 1066
mp 3518 4787 4788
mp 80 1066 4789
intro 4790
= 3992 645
subst 3217 118 0 1066 3995
+ 2 17
= 4794 645
subst 4681 0 5 4003 4692
subst 4795 516 17 4000 4796
subst 4792 0 118 4793 4797
subst 3990 973 516 4798 1066
= 4030 4231
subst 3242 241 645 1066 4033
+ 3997 5
= 4802 4231
subst 4661 464 1 4042 4674
subst 4803 0 103 4039 4804
subst 4800 645 241 4801 4805
subst 4029 972 4229 4806 4058
subst 4594 972 516 4799 4807
mp 4582 4656 4808
intro 4809
mp 1078 4810 4071
intro 4811
mp 218 4812 4079
intro 4813
mp 3536 4814 4082
mp 80 1066 4815
intro 4816
= 1 624
= 624 1
= 3992 3538
= 4794 3538
subst 4552 464 5 4297 4567
subst 4821 516 17 4000 4822
subst 4820 0 118 4793 4823
subst 3990 973 4202 4824 1066
= 4030 624
= 4802 624
subst 4531 0 1 3305 4542
subst 4827 0 103 4039 4828
subst 4826 645 241 4801 4829
subst 4029 972 645 4830 4058
subst 4819 972 4202 4825 4831
refl 645
law 4833
subst 4818 645 4202 4832 4834
mp 4385 4526 4835
intro 4836
mp 173 4837 4328
intro 4838
mp 3530 4839 4336
intro 4840
mp 3532 4841 1066
mp 80 1066 4842
intro 4843
mp 3533 4817 4844
intro 4845
dne 4846
intro 4847
mp 3537 4848 4362
intro 4849
mp 3525 4850 4370
intro 4851
mp 617 4852 4378
intro 4853
mp 3528 4854 4381
mp 80 1066 4855
intro 4856
= 3992 0
= 4794 0
subst 4304 0 5 4003 4311
subst 4859 0 17 3352 4860
subst 4858 0 118 4793 4861
subst 3990 973 0 4862 1066
= 4030 4163
= 4802 4163
subst 4296 464 1 4042 4252
subst 4865 516 103 4549 4866
subst 4864 645 241 4801 4867
subst 4029 972 4198 4868 4058
subst 4210 972 0 4863 4869
mp 4290 4293 4870
mp 4168 4289 4871
mp 4094 4162 4872
mp 4089 4090 4873
intro 4874
mp 1078 4875 4071
intro 4876
mp 218 4877 4079
intro 4878
mp 3536 4879 4082
mp 80 1066 4880
intro 4881
= 3992 516
= 4794 516
subst 4041 464 5 4297 4053
subst 4884 0 17 3352 4885
subst 4883 0 118 4793 4886
subst 3990 973 464 4887 1066
= 4030 3564
= 4802 3564
subst 4002 0 1 3305 4024
subst 4890 516 103 4549 4891
subst 4889 645 241 4801 4892
subst 4029 972 3538 4893 4058
subst 3565 972 464 4888 4894
mp 3539 3986 4895
intro 4896
mp 173 4897 4328
intro 4898
mp 3530 4899 4336
intro 4900
mp 3532 4901 1066
mp 80 1066 4902
intro 4903
mp 3533 4882 4904
intro 4905
dne 4906
intro 4907
mp 3537 4908 4362
intro 4909
mp 223 4910 4721
intro 4911
mp 3520 4912 4729
intro 4913
mp 3523 4914 1066
mp 80 1066 4915
intro 4916
mp 3524 4857 4917
intro 4918
dne 4919
intro 4920
mp 3529 4921 4769
intro 4922
mp 615 1066 1066
intro 4924
intro 4925
mp 3512 1066 4926
intro 4927
dne 4928
mp 615 4923 4929
intro 4930
mp 3511 1066 1066
intro 4932
intro 4933
mp 3512 1066 4934
intro 4935
dne 4936
mp 3511 4931 4937
intro 4938
mp 3513 4939 1066
mp 80 1066 4940
intro 4941
mp 3514 4791 4942
intro 4943
dne 4944
intro 4945
= 1740 1
* 378 241
= 4948 0
= 378 1
imp 4950 614
imp 4951 80
imp 4952 80
imp 4755 80
imp 943 4954
imp 4955 80
imp 4953 4956
imp 4949 4957
imp 4947 4958
+ 464 5
= 4960 1
* 464 5
= 4962 0
= 464 1
imp 4964 219
imp 4965 80
imp 4966 80
imp 1256 169
imp 4968 80
imp 4967 4969
imp 4963 4970
imp 4961 4971
all 4972
spec 230 241 1066
spec 4973 118 4974
spec 4959 645 4975
mp 940 4976 1066
mp 942 4977 1066
mp 3519 4946 4978
intro 4979
mp 964 1066 1066
intro 4981
intro 4982
mp 966 1066 4983
intro 4984
dne 4985
mp 964 4980 4986
intro 4987
mp 963 1066 1066
intro 4989
intro 4990
mp 966 1066 4991
intro 4992
dne 4993
mp 963 4988 4994
intro 4995
mp 967 1066 1066
intro 4997
intro 4998
mp 969 1066 4999
intro 5000
dne 5001
mp 967 4996 5002
intro 5003
mp 962 1066 1066
intro 5005
intro 5006
mp 969 1066 5007
intro 5008
dne 5009
mp 962 5004 5010
intro 5011
mp 970 5012 1066
intro 5013
mp 955 1066 1066
intro 5015
intro 5016
mp 957 1066 5017
intro 5018
dne 5019
mp 955 5014 5020
intro 5021
mp 954 1066 1066
intro 5023
intro 5024
mp 957 1066 5025
intro 5026
dne 5027
mp 954 5022 5028
intro 5029
mp 958 1066 1066
intro 5031
intro 5032
mp 960 1066 5033
intro 5034
dne 5035
mp 958 5030 5036
intro 5037
mp 952 1066 1066
intro 5039
intro 5040
mp 960 1066 5041
intro 5042
dne 5043
mp 952 5038 5044
intro 5045
mp 961 5046 1066
intro 5047
mp 944 1066 1066
intro 5049
intro 5050
mp 946 1066 5051
intro 5052
dne 5053
mp 944 5048 5054
intro 5055
mp 942 1066 1066
intro 5057
intro 5058
mp 946 1066 5059
intro 5060
dne 5061
mp 942 5056 5062
intro 5063
mp 947 1066 1066
intro 5065
intro 5066
mp 949 1066 5067
intro 5068
dne 5069
mp 947 5064 5070
intro 5071
mp 940 1066 1066
intro 5073
intro 5074
mp 949 1066 5075
intro 5076
dne 5077
mp 940 5072 5078
intro 5079
mp 950 5080 1066
intro 5081
intro 5082
intro 5083
intro 5084
intro 5085
intro 5086
intro 5087
intro 5088
intro 5089
intro 5090
intro 5091
gen 5092
gen 5093
gen 5094
gen 5095
gen 5096
gen 5097
gen 5098
gen 5099
gen 5100
gen 5101
gen 5102
gen 5103
gen 5104
intro 5105
gen 5106
mp 1000 3510 5107
intro 5108
imp 511 206
all 5110
imp 609 5111
all 5112
imp 426 206
all 5114
ind 609
imp 377 480
all 5117
all 5118
imp 5119 415
imp 5120 80
imp 5121 80
imp 373 5122
imp 5123 80
imp 5124 80
all 5125
imp 5126 80
imp 5127 80
all 5128
imp 5129 80
imp 5130 427
spec 429 5 1066
spec 5131 1 5132
mp 426 5133 1066
subst 3302 1 51 5134 3304
spec 83 51 1066
subst 206 51 1 5135 5136
intro 5137
gen 5138
mp 5115 5116 5139
= 151 919
imp 5141 80
all 5142
imp 5143 80
imp 5144 532
all 5145
all 5146
s 242
* 5148 5
s 5149
= 402 5150
imp 5151 80
all 5152
imp 5153 80
* 1 5150
+ 5155 103
= 17 5156
imp 5157 80
all 5158
imp 5159 80
imp 5160 80
imp 5154 5161
imp 5162 80
imp 5163 80
imp 5147 5164
imp 5165 80
imp 5166 80
imp 373 5167
imp 5168 80
imp 5169 80
all 5170
imp 5171 80
imp 5172 80
all 5173
imp 5174 80
= 151 516
imp 5176 80
all 5177
imp 5178 80
imp 5179 689
all 5180
all 5181
* 459 5
s 5183
= 402 5184
imp 5185 80
all 5186
imp 5187 80
* 1 5184
+ 5189 103
= 17 5190
imp 5191 80
all 5192
imp 5193 80
imp 5194 80
imp 5188 5195
imp 5196 80
imp 5197 80
imp 5182 5198
imp 5199 80
imp 5200 80
imp 373 5201
imp 5202 80
imp 5203 80
all 5204
imp 5205 80
imp 5206 80
all 5207
imp 5208 80
* 1 118
= 5 5210
imp 5211 80
imp 5209 5212
imp 5213 80
imp 5214 80
all 5215
imp 5216 80
imp 5175 5217
imp 463 689
all 5219
all 5220
imp 5221 500
imp 5222 80
imp 5223 80
imp 373 5224
imp 5225 80
imp 5226 80
all 5227
imp 5228 80
imp 5229 80
all 5230
imp 5231 80
imp 515 640
all 5233
all 5234
imp 5235 551
imp 5236 80
imp 5237 80
imp 373 5238
imp 5239 80
imp 5240 80
all 5241
imp 5242 80
imp 5243 80
all 5244
imp 5245 80
* 1 241
= 5 5247
imp 5248 80
imp 5246 5249
imp 5250 80
imp 5251 80
all 5252
imp 5253 80
imp 5232 5254
all 5255
spec 573 17 1066
spec 5256 5 5257
spec 5218 1 5258
mp 511 5259 1066
mp 564 1066 1066
intro 5261
intro 5262
mp 566 1066 5263
intro 5264
dne 5265
subst 1045 5 563 5266 3295
spec 213 1 1066
spec 212 103 5268
imp 5209 206
spec 5270 1 1066
mp 562 1066 1066
intro 5272
intro 5273
mp 566 1066 5274
intro 5275
dne 5276
mp 562 5271 5277
mp 206 5269 5278
mp 3179 5279 1066
subst 206 563 5 5267 5280
mp 202 1066 5281
intro 5282
gen 5283
mp 569 5260 5284
intro 5285
dne 5286
intro 5287
gen 5288
intro 5289
gen 5290
mp 5113 5140 5291
intro 5292
gen 5293
mp 612 5109 5294
intro 5295
= 17 5210
imp 5297 80
imp 5209 5298
imp 5299 80
imp 5300 80
all 5301
imp 5302 80
= 151 645
imp 5304 80
all 5305
imp 5306 80
imp 5307 640
all 5308
all 5309
* 919 5
s 5311
= 402 5312
imp 5313 80
all 5314
imp 5315 80
* 1 5312
+ 5317 103
= 17 5318
imp 5319 80
all 5320
imp 5321 80
imp 5322 80
imp 5316 5323
imp 5324 80
imp 5325 80
imp 5310 5326
imp 5327 80
imp 5328 80
imp 373 5329
imp 5330 80
imp 5331 80
all 5332
imp 5333 80
imp 5334 80
all 5335
imp 5336 80
= 103 5247
imp 5338 80
imp 5337 5339
imp 5340 80
imp 5341 80
all 5342
imp 5343 80
* 242 17
s 5345
= 7 5346
imp 5347 80
all 5348
imp 5349 80
* 1 5346
+ 5351 5
= 103 5352
imp 5353 80
all 5354
imp 5355 80
imp 5356 80
imp 5350 5357
imp 5358 80
imp 5359 80
all 5360
= 241 301
imp 5362 80
all 5363
imp 5364 80
imp 5365 80
imp 299 5366
imp 5367 80
imp 5368 80
all 5369
imp 5370 80
all 5371
spec 457 5 1066
spec 5372 1 5373
spec 455 103 5374
= 151 624
imp 5376 80
all 5377
imp 5378 80
imp 5379 1226
all 5380
all 5381
* 1445 5
s 5383
= 402 5384
imp 5385 80
all 5386
imp 5387 80
* 1 5384
+ 5389 103
= 17 5390
imp 5391 80
all 5392
imp 5393 80
imp 5394 80
imp 5388 5395
imp 5396 80
imp 5397 80
imp 5382 5398
imp 5399 80
imp 5400 80
imp 373 5401
imp 5402 80
imp 5403 80
all 5404
imp 5405 80
imp 5406 80
all 5407
imp 5408 80
* 1 378
= 118 5410
imp 5411 80
imp 5409 5412
imp 5413 80
imp 5414 80
all 5415
imp 5416 80
spec 5415 1 1066
= 118 366
imp 5419 80
all 5420
imp 5421 80
imp 5422 80
imp 364 5423
imp 5424 80
= 378 301
imp 5426 80
all 5427
imp 5428 80
imp 5429 80
imp 299 5430
imp 5431 80
= 378 681
imp 5433 80
all 5434
imp 5435 80
imp 5436 80
imp 680 5437
imp 5438 80
imp 5432 5439
imp 5179 5440
all 5441
all 5442
= 151 5184
imp 5444 80
all 5445
imp 5446 80
+ 5189 17
= 118 5448
imp 5449 80
all 5450
imp 5451 80
imp 5452 80
imp 5447 5453
imp 5454 80
imp 5455 80
imp 5443 5456
imp 5457 80
imp 5458 80
imp 5425 5459
imp 5460 80
imp 5461 80
all 5462
imp 5463 80
spec 5335 17 1066
* 51 17
s 5466
= 358 5467
imp 5468 80
all 5469
imp 5470 80
* 1 5467
+ 5472 51
= 103 5473
imp 5474 80
all 5475
imp 5476 80
imp 5477 80
imp 5471 5478
imp 5479 80
* 150 118
s 5481
= 7 5482
imp 5483 80
all 5484
imp 5485 80
* 1 5482
+ 5487 5
= 241 5488
imp 5489 80
all 5490
imp 5491 80
imp 5492 80
imp 5486 5493
imp 5494 80
* 382 118
s 5496
= 519 5497
imp 5498 80
all 5499
imp 5500 80
* 1 5497
+ 5502 517
= 241 5503
imp 5504 80
all 5505
imp 5506 80
imp 5507 80
imp 5501 5508
imp 5509 80
imp 5495 5510
imp 515 5511
all 5512
all 5513
imp 5514 5360
imp 5515 80
imp 5516 80
imp 5480 5517
imp 5518 80
spec 5462 5 1066
mp 5480 1066 1066
= 402 1445
imp 5522 80
all 5523
imp 5524 80
* 262 241
s 5526
= 7 5527
imp 5528 80
all 5529
imp 5530 80
* 1 5527
+ 5532 5
= 378 5533
imp 5534 80
all 5535
imp 5536 80
imp 5537 80
imp 5531 5538
imp 5539 80
s 262
* 5541 241
s 5542
= 676 5543
imp 5544 80
all 5545
imp 5546 80
* 1 5543
+ 5548 674
= 378 5549
imp 5550 80
all 5551
imp 5552 80
imp 5553 80
imp 5547 5554
imp 5555 80
imp 5540 5556
imp 5525 5557
= 151 646
imp 5559 80
all 5560
imp 5561 80
* 150 378
s 5563
= 7 5564
imp 5565 80
all 5566
imp 5567 80
* 1 5564
+ 5569 5
= 464 5570
imp 5571 80
all 5572
imp 5573 80
imp 5574 80
imp 5568 5575
imp 5576 80
* 382 378
s 5578
= 627 5579
imp 5580 80
all 5581
imp 5582 80
* 1 5579
+ 5584 625
= 464 5585
imp 5586 80
all 5587
imp 5588 80
imp 5589 80
imp 5583 5590
imp 5591 80
imp 5577 5592
imp 5562 5593
all 5594
spec 5595 5 1066
spec 5558 1 5596
+ 464 1
= 5598 919
imp 5599 80
all 5600
imp 5601 80
= 402 516
imp 5603 80
all 5604
imp 5605 80
= 4217 5
imp 5607 80
all 5608
imp 5609 80
= 402 5
imp 5611 80
all 5612
imp 5613 80
imp 5610 5614
imp 5606 5615
= 240 17
imp 5617 80
all 5618
imp 5619 80
= 240 5
imp 5621 80
all 5622
imp 5623 80
imp 99 5624
imp 5620 5625
all 5626
spec 116 6 1066
spec 5627 378 5628
spec 5616 459 5629
mp 515 5630 1066
spec 93 378 1066
mp 5602 5631 5632
mp 5144 5597 5633
mp 5495 5634 1066
intro 5635
intro 5636
gen 5637
gen 5638
mp 5514 1066 5639
mp 5359 5640 1066
intro 5641
mp 5516 5521 5642
intro 5643
mp 5519 5520 5644
intro 5645
mp 5464 5465 5646
intro 5647
mp 5337 1066 5648
* 5148 17
s 5650
= 381 5651
imp 5652 80
all 5653
imp 5654 80
* 1 5651
+ 5656 379
= 103 5657
imp 5658 80
all 5659
imp 5660 80
imp 5661 80
imp 5655 5662
imp 5663 80
= 240 5651
imp 5665 80
all 5666
imp 5667 80
+ 5656 118
= 103 5669
imp 5670 80
all 5671
imp 5672 80
imp 5673 80
imp 5668 5674
imp 5675 80
s 459
* 5677 103
s 5678
= 644 5679
imp 5680 80
all 5681
imp 5682 80
* 1 5679
+ 5684 241
= 118 5685
imp 5686 80
all 5687
imp 5688 80
imp 5689 80
imp 5683 5690
imp 5691 80
= 7 5679
imp 5693 80
all 5694
imp 5695 80
+ 5684 5
= 118 5697
imp 5698 80
all 5699
imp 5700 80
imp 5701 80
imp 5696 5702
imp 5703 80
imp 5704 4741
imp 5692 5705
s 919
* 5707 118
s 5708
= 151 5709
imp 5710 80
all 5711
imp 5712 80
* 1 5709
+ 5714 17
= 241 5715
imp 5716 80
all 5717
imp 5718 80
imp 5719 80
imp 5713 5720
imp 5721 80
= 7 5709
imp 5723 80
all 5724
imp 5725 80
+ 5714 5
= 241 5727
imp 5728 80
all 5729
imp 5730 80
imp 5731 80
imp 5726 5732
imp 5733 80
imp 5734 95
imp 5722 5735
all 5736
= 151 5527
imp 5738 80
all 5739
imp 5740 80
+ 5532 17
= 378 5742
imp 5743 80
all 5744
imp 5745 80
imp 5746 80
imp 5741 5747
imp 5748 80
imp 5540 95
imp 5749 5750
all 5751
all 5752
= 464 330
imp 5754 80
all 5755
imp 5756 80
imp 5757 80
imp 328 5758
imp 5759 80
= 464 342
imp 5761 80
all 5762
imp 5763 80
imp 5764 80
imp 341 5765
imp 5766 80
imp 5767 95
imp 5760 5768
all 5769
all 5770
all 5771
spec 355 17 1066
spec 5772 5 5773
spec 5753 239 5774
spec 5737 103 5775
spec 5706 5247 5776
mp 5676 5777 1066
= 644 242
imp 5779 80
all 5780
imp 5781 80
= 1230 459
imp 5783 80
all 5784
imp 5785 80
* 459 103
s 5787
= 7 5788
imp 5789 80
all 5790
imp 5791 80
* 1 5788
+ 5793 5
= 118 5794
imp 5795 80
all 5796
imp 5797 80
imp 5798 80
imp 5792 5799
imp 5800 80
= 467 5679
imp 5802 80
all 5803
imp 5804 80
+ 5684 465
= 118 5806
imp 5807 80
all 5808
imp 5809 80
imp 5810 80
imp 5805 5811
imp 5812 80
imp 5801 5813
imp 5786 5814
imp 5144 5511
all 5816
spec 5817 118 1066
spec 5815 1 5818
spec 83 239 1066
mp 5782 5819 5820
mp 5359 5821 1066
mp 5664 5778 5822
mp 5338 5649 5823
intro 5824
mp 5341 5418 5825
intro 5826
mp 5417 1066 5827
intro 5828
gen 5829
mp 5361 5375 5830
intro 5831
dne 5832
intro 5833
mp 499 1066 1066
intro 5835
intro 5836
mp 501 1066 5837
intro 5838
dne 5839
mp 499 5834 5840
intro 5841
mp 483 1066 1066
intro 5843
intro 5844
mp 501 1066 5845
intro 5846
dne 5847
mp 483 5842 5848
intro 5849
mp 502 1066 1066
intro 5851
intro 5852
mp 504 1066 5853
intro 5854
dne 5855
mp 502 5850 5856
intro 5857
mp 373 1066 1066
intro 5859
intro 5860
mp 504 1066 5861
intro 5862
dne 5863
mp 373 5858 5864
intro 5865
mp 505 5866 1066
mp 5344 1066 5867
intro 5868
gen 5869
mp 507 1066 5870
intro 5871
dne 5872
mp 5303 1066 5873
intro 5874
gen 5875
mp 510 1066 5876
intro 5877
dne 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 574 5296 5883
intro 5884
imp 317 80
all 5886
* 324 1
+ 5888 5
= 5889 17
imp 5890 80
all 5891
imp 5892 80
imp 5893 80
imp 341 5894
imp 5895 80
imp 5896 80
all 5897
imp 5898 80
* 175 5
spec 446 5900 1066
spec 5899 17 5901
imp 349 80
all 5903
imp 5904 80
spec 5903 1 1066
= 5889 241
imp 5907 80
all 5908
imp 5909 80
imp 5910 80
imp 341 5911
imp 5912 80
imp 5913 349
* 150 241
s 5915
= 7 5916
imp 5917 80
all 5918
imp 5919 80
* 5916 1
+ 5921 5
= 5922 378
imp 5923 80
all 5924
imp 5925 80
imp 5926 80
imp 5920 5927
imp 5928 80
* 1 5916
+ 5930 5
= 378 5931
imp 5932 80
all 5933
imp 5934 80
imp 5935 80
imp 5920 5936
imp 5937 80
imp 5929 5938
all 5939
= 310 464
imp 5941 80
all 5942
imp 5943 80
imp 5944 80
imp 299 5945
imp 5946 80
= 464 301
imp 5948 80
all 5949
imp 5950 80
imp 5951 80
imp 299 5952
imp 5953 80
imp 5947 5954
all 5955
all 5956
spec 451 103 1066
spec 5957 17 5958
spec 5940 5 5959
spec 5914 1 5960
mp 317 5961 1066
mp 308 5906 5962
intro 5963
mp 5905 1066 5964
intro 5965
gen 5966
mp 5887 5902 5967
intro 5968
dne 5969
gen 5970
gen 5971
gen 5972
mp 458 5885 5973
intro 5974
mp 299 1066 1066
intro 5976
intro 5977
mp 316 1066 5978
intro 5979
dne 5980
mp 299 1066 5981
mp 314 1066 1066
intro 5983
intro 5984
mp 316 1066 5985
intro 5986
dne 5987
spec 332 1 1066
* 324 5
+ 5990 17
= 5991 42
= 5888 329
spec 63 295 1066
spec 5993 1 5994
refl 310
law 5996
subst 5992 309 300 5995 5997
= 1 5991
subst 5999 310 118 1066 5997
subst 4755 310 301 5998 6000
mp 302 5989 6001
intro 6002
mp 334 1066 6003
intro 6004
gen 6005
mp 313 5988 6006
intro 6007
dne 6008
mp 305 5982 6009
intro 6010
intro 6011
gen 6012
gen 6013
gen 6014
gen 6015
mp 452 5975 6016
intro 6017
= 280 150
imp 6019 80
all 6020
imp 6021 80
imp 6022 80
imp 279 6023
imp 6024 80
imp 6025 80
all 6026
imp 6027 80
imp 445 6028
all 6029
= 3409 0
imp 6031 80
all 6032
imp 6033 80
imp 6034 80
imp 3407 6035
imp 6036 80
imp 6037 80
all 6038
imp 6039 80
ind 445
+ 55 0
= 6042 0
imp 6043 80
all 6044
imp 6045 80
imp 6046 80
imp 434 6047
imp 6048 80
spec 6038 0 1066
spec 434 1 1066
mp 434 1066 6051
* 175 0
+ 6053 0
= 6054 0
spec 6044 0 1066
* 6 0
+ 6057 0
= 6058 1
mul0 175
law 6060
add0 6053
law 6062
subst 6059 6053 0 6061 6063
mp 6055 6056 6064
intro 6065
mp 6046 6052 6066
intro 6067
mp 6049 6050 6068
intro 6069
mp 6040 6041 6070
+ 250 5
= 6072 262
imp 6073 80
all 6074
imp 6075 80
imp 6076 80
imp 3424 6077
imp 6078 80
imp 6079 80
all 6080
imp 6081 80
mp 439 1066 1066
intro 6083
intro 6084
mp 441 1066 6085
intro 6086
dne 6087
* 242 1
+ 6089 5
= 6090 239
imp 6091 80
all 6092
imp 6093 80
imp 6094 80
imp 3440 6095
imp 6096 80
imp 6097 80
all 6098
imp 6099 80
= 6 262
imp 6101 80
+ 382 1
= 6103 239
imp 6104 80
all 6105
imp 6106 80
+ 250 150
= 6108 262
imp 6109 80
all 6110
imp 6111 80
imp 6112 80
imp 6107 6113
imp 6114 80
spec 6098 6 1066
= 151 239
imp 6117 80
all 6118
imp 6119 80
= 150 1
imp 6121 80
+ 5541 1
= 6123 5
imp 6124 80
all 6125
imp 6126 80
imp 6122 6127
imp 5614 6128
spec 192 6 1066
spec 6129 262 6130
mp 6120 6131 1066
mp 6102 6132 1066
mp 6107 1066 6133
+ 267 6
= 6135 150
spec 6110 1 1066
+ 247 150
= 6138 1
s 280
+ 247 17
s 6141
= 6142 175
refl 6140
law 6144
subst 6143 280 17 1066 6145
addS 267 5
law 6147
subst 6139 6140 150 6146 6148
mp 6136 6137 6149
intro 6150
mp 6112 6134 6151
intro 6152
mp 6115 6116 6153
intro 6154
mp 6100 1066 6155
intro 6156
= 198 239
imp 6158 80
all 6159
imp 6160 80
+ 250 0
= 6162 262
imp 6163 80
all 6164
imp 6165 80
imp 6166 80
imp 6161 6167
imp 6168 80
spec 6098 0 1066
spec 434 103 1066
mp 6161 1066 6171
* 262 175
+ 6173 0
= 6174 150
spec 6164 175 1066
* 239 6
+ 6177 0
= 6178 1
+ 267 262
+ 247 239
= 6181 1
+ 61 1
+ 61 150
= 6183 6184
= 1 239
= 1 150
refl 6
law 6188
subst 6187 6 262 1066 6189
refl 262
law 6191
subst 6186 262 6 6190 6192
+ 55 6
refl 6194
law 6195
subst 6185 6 262 6193 6196
subst 6182 6135 150 6149 6197
mulS 262 1
law 6199
add0 6173
law 6201
subst 6179 6173 6180 6200 6202
subst 6179 6180 150 6198 6203
mp 6175 6176 6204
intro 6205
mp 6166 6172 6206
intro 6207
mp 6169 6170 6208
intro 6209
mp 6100 1066 6210
intro 6211
mp 6102 6157 6212
intro 6213
dne 6214
mp 6100 1066 6215
intro 6216
gen 6217
mp 438 6088 6218
intro 6219
dne 6220
intro 6221
mp 279 1066 1066
intro 6223
intro 6224
mp 441 1066 6225
intro 6226
dne 6227
mp 279 6222 6228
mp 6082 1066 6229
intro 6230
gen 6231
mp 444 1066 6232
intro 6233
dne 6234
intro 6235
gen 6236
mp 6030 6071 6237
gen 6238
mp 447 6018 6239
intro 6240
gen 3340
mp 435 6241 6242
intro 6243
= 5 51
= 17 51
= 240 5467
imp 6247 80
all 6248
imp 6249 80
+ 5472 118
= 103 6251
imp 6252 80
all 6253
imp 6254 80
imp 6255 80
imp 6250 6256
imp 6257 80
= 7 5467
imp 6259 80
all 6260
imp 6261 80
+ 5472 5
= 103 6263
imp 6264 80
all 6265
imp 6266 80
imp 6267 80
imp 6262 6268
imp 6269 80
imp 6270 4348
imp 6258 6271
* 51 103
s 6273
= 151 6274
imp 6275 80
all 6276
imp 6277 80
* 1 6274
+ 6279 17
= 118 6280
imp 6281 80
all 6282
imp 6283 80
imp 6284 80
imp 6278 6285
imp 6286 80
= 7 6274
imp 6288 80
all 6289
imp 6290 80
+ 6279 5
= 118 6292
imp 6293 80
all 6294
imp 6295 80
imp 6296 80
imp 6291 6297
imp 6298 80
imp 6299 95
imp 6287 6300
all 6301
= 378 330
imp 6303 80
all 6304
imp 6305 80
imp 6306 80
imp 328 6307
imp 6308 80
= 378 342
imp 6310 80
all 6311
imp 6312 80
imp 6313 80
imp 341 6314
imp 6315 80
imp 6316 95
imp 6309 6317
all 6318
all 6319
all 6320
spec 355 5 1066
spec 6321 1 6322
spec 353 0 6323
spec 6302 17 6324
spec 6272 51 6325
mp 414 6326 1066
mp 373 6327 1066
intro 6328
mp 414 1066 1066
intro 6330
intro 6331
mp 416 1066 6332
intro 6333
dne 6334
mp 414 6329 6335
intro 6336
mp 401 1066 1066
intro 6338
intro 6339
mp 416 1066 6340
intro 6341
dne 6342
mp 401 6337 6343
intro 6344
mp 417 1066 1066
intro 6346
intro 6347
mp 419 1066 6348
intro 6349
dne 6350
mp 417 6345 6351
intro 6352
mp 419 1066 5861
intro 6354
dne 6355
mp 373 6353 6356
intro 6357
mp 420 6358 1066
mp 6246 1066 6359
intro 6360
gen 6361
mp 422 1066 6362
intro 6363
dne 6364
mp 6245 1066 6365
intro 6366
gen 6367
mp 425 1066 6368
intro 6369
dne 6370
intro 6371
gen 6372
gen 6373
mp 430 6244 6374
intro 6375
+ 5888 17
= 6377 241
imp 6378 80
all 6379
imp 6380 80
imp 6381 80
imp 328 6382
imp 6383 80
* 239 241
s 6385
= 402 6386
imp 6387 80
all 6388
imp 6389 80
* 6386 1
+ 6391 103
= 6392 378
imp 6393 80
all 6394
imp 6395 80
imp 6396 80
imp 6390 6397
imp 6398 80
= 7 6386
imp 6400 80
all 6401
imp 6402 80
+ 6391 5
= 6404 378
imp 6405 80
all 6406
imp 6407 80
imp 6408 80
imp 6403 6409
imp 6410 80
imp 6411 217
imp 6399 6412
* 242 378
s 6414
= 151 6415
imp 6416 80
all 6417
imp 6418 80
* 6415 1
+ 6420 17
= 6421 464
imp 6422 80
all 6423
imp 6424 80
imp 6425 80
imp 6419 6426
imp 6427 80
= 7 6415
imp 6429 80
all 6430
imp 6431 80
+ 6420 5
= 6433 464
imp 6434 80
all 6435
imp 6436 80
imp 6437 80
imp 6432 6438
imp 6439 80
imp 6440 95
imp 6428 6441
all 6442
= 268 516
imp 6444 80
all 6445
imp 6446 80
imp 6447 80
imp 266 6448
imp 6449 80
= 280 516
imp 6451 80
all 6452
imp 6453 80
imp 6454 80
imp 279 6455
imp 6456 80
imp 6457 95
imp 6450 6458
all 6459
all 6460
spec 292 118 1066
spec 6461 294 6462
spec 6443 5 6463
spec 6413 1 6464
* 1 6386
+ 6466 5
= 378 6467
imp 6468 80
all 6469
imp 6470 80
imp 6471 80
imp 6403 6472
imp 6473 80
imp 6474 6411
* 5564 1
+ 6476 5
= 6477 464
imp 6478 80
all 6479
imp 6480 80
imp 6481 80
imp 5568 6482
imp 6483 80
imp 5577 6484
all 6485
= 516 301
imp 6487 80
all 6488
imp 6489 80
imp 6490 80
imp 299 6491
imp 6492 80
= 310 516
imp 6494 80
all 6495
imp 6496 80
imp 6497 80
imp 299 6498
imp 6499 80
imp 6493 6500
all 6501
all 6502
spec 321 118 1066
spec 6503 103 6504
spec 6486 17 6505
spec 6475 5 6506
mp 337 6507 1066
mp 6384 6465 6508
spec 6475 1 6506
mp 349 6510 1066
mp 5913 6509 6511
intro 6512
intro 6513
gen 6514
gen 6515
gen 6516
gen 6517
gen 6518
mp 356 6376 6519
intro 6520
mp 307 1066 5978
intro 6522
dne 6523
mp 299 1066 6524
mp 305 1066 1066
intro 6526
intro 6527
mp 307 1066 6528
intro 6529
dne 6530
spec 6379 1 1066
= 5991 1
subst 3217 118 301 1066 3995
subst 6533 301 118 6534 5998
mp 311 6532 6535
intro 6536
mp 6381 1066 6537
intro 6538
gen 6539
mp 304 6531 6540
intro 6541
dne 6542
mp 314 6525 6543
intro 6544
intro 6545
gen 6546
gen 6547
gen 6548
gen 6549
mp 322 6521 6550
intro 6551
imp 252 80
all 6553
= 103 17
= 248 6141
= 3103 3991
= 118 103
imp 6557 6558
+ 1 241
= 6560 13
= 241 5
imp 6561 6562
all 6563
spec 46 103 1066
spec 6564 17 6565
spec 6559 247 6566
+ 5345 118
= 6568 1
+ 6089 103
+ 5345 103
= 6570 6571
imp 1562 80
all 6573
imp 6574 80
imp 6575 217
imp 112 6576
spec 196 5 1066
spec 6577 1 6578
= 402 242
imp 6580 80
all 6581
imp 6582 80
= 240 459
imp 6584 80
all 6585
imp 6586 80
+ 536 103
= 6588 378
+ 6089 118
= 6590 378
imp 6591 186
imp 6589 6592
imp 6587 6593
= 644 919
imp 6595 80
all 6596
imp 6597 80
+ 5183 118
= 6599 464
* 459 1
+ 6601 241
= 6602 464
imp 6603 186
imp 6600 6604
imp 6598 6605
all 6606
= 1230 1445
imp 6608 80
all 6609
imp 6610 80
+ 5311 241
= 6612 516
* 919 1
+ 6614 17
= 6615 516
imp 6616 186
imp 6613 6617
imp 6611 6618
all 6619
all 6620
= 240 646
imp 6622 80
all 6623
imp 6624 80
+ 5383 103
= 6626 645
* 1445 1
+ 6628 17
= 6629 645
imp 6630 186
imp 6627 6631
imp 6625 6632
all 6633
all 6634
all 6635
= 248 624
= 251 624
imp 6638 186
imp 6637 6639
imp 246 6640
all 6641
all 6642
all 6643
all 6644
spec 260 241 1066
spec 6645 118 6646
spec 6636 17 6647
spec 6621 103 6648
spec 6607 1 6649
spec 6594 5 6650
mp 6583 6651 1066
mp 252 6652 1066
mp 249 6653 1066
mp 99 6579 6654
= 644 459
imp 6656 80
all 6657
imp 6658 80
= 6568 378
= 6570 378
imp 6661 6575
imp 6660 6662
imp 6659 6663
= 1230 919
imp 6665 80
all 6666
imp 6667 80
+ 5183 241
= 6669 464
+ 6601 118
= 6671 464
imp 6672 186
imp 6670 6673
imp 6668 6674
all 6675
= 920 1445
imp 6677 80
all 6678
imp 6679 80
+ 5311 378
= 6681 516
imp 6682 6617
imp 6680 6683
all 6684
all 6685
spec 6636 103 6647
spec 6686 17 6687
spec 6676 5 6688
spec 6664 1 6689
mp 246 6690 1066
mp 249 6691 1066
mp 252 6692 1066
mp 186 6655 6693
subst 1045 5 1 6694 3295
subst 3302 1 5 6695 3304
refl 6141
law 6697
subst 6572 5 1 6696 6698
= 1 6588
refl 251
law 6701
subst 6700 251 241 1066 6702
subst 4950 251 6141 6699 6703
subst 6569 241 6141 6704 1066
mp 6556 6567 6705
mp 6555 1066 6706
intro 6707
gen 6708
mp 6554 1066 6709
intro 6710
dne 6711
mp 37 1066 6712
intro 6713
gen 6714
mp 271 1066 6715
intro 6716
dne 6717
intro 6718
mp 284 1066 1066
intro 6720
intro 6721
mp 286 1066 6722
intro 6723
dne 6724
mp 284 6719 6725
intro 6726
mp 286 1066 6225
intro 6728
dne 6729
mp 279 6727 6730
intro 6731
mp 287 6732 1066
intro 6733
mp 272 1066 1066
intro 6735
intro 6736
mp 274 1066 6737
intro 6738
dne 6739
mp 272 6734 6740
intro 6741
intro 3456
intro 6743
mp 274 1066 6744
intro 6745
dne 6746
mp 266 6742 6747
intro 6748
mp 275 6749 1066
intro 6750
intro 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 293 6552 6756
intro 6757
s 6568
+ 6759 1
= 6760 6568
imp 6761 80
all 6762
imp 6763 80
spec 163 248 1066
+ 6588 1
= 6766 6568
imp 6767 80
all 6768
imp 6769 80
= 6760 6588
imp 6771 80
all 6772
imp 6773 80
+ 5787 241
s 6775
+ 6776 1
* 459 17
+ 6778 118
= 6777 6779
imp 6780 80
all 6781
imp 6782 80
+ 6779 1
= 6784 5
imp 6785 80
all 6786
imp 6787 80
= 6777 5
imp 6789 80
all 6790
imp 6791 80
imp 6788 6792
imp 6783 6793
* 919 118
+ 6795 378
s 6796
+ 6797 1
= 6798 17
imp 6799 80
all 6800
imp 6801 80
= 6798 5
imp 6803 80
all 6804
imp 6805 80
imp 99 6806
imp 6802 6807
all 6808
s 248
spec 116 6810 1066
spec 6809 251 6811
spec 6794 248 6812
+ 5345 242
+ 6814 1
= 6815 6588
imp 6816 80
all 6817
imp 6818 80
= 6760 6814
imp 6820 80
all 6821
imp 6822 80
+ 5787 459
= 6777 6824
imp 6825 80
all 6826
imp 6827 80
+ 6824 1
= 6829 5
imp 6830 80
all 6831
imp 6832 80
imp 6833 6792
imp 6828 6834
spec 6809 6181 6811
spec 6835 251 6836
+ 5345 239
+ 6838 1
= 6839 6814
imp 6840 80
all 6841
imp 6842 80
= 6760 6838
imp 6844 80
all 6845
imp 6846 80
+ 5787 242
= 6777 6848
imp 6849 80
all 6850
imp 6851 80
+ 6848 1
= 6853 5
imp 6854 80
all 6855
imp 6856 80
imp 6857 6792
imp 6852 6858
+ 247 262
spec 6809 6860 6811
spec 6859 6181 6861
= 6810 6860
= 6759 1
imp 6864 6792
spec 101 6810 1066
spec 6865 6860 6866
= 1 6838
addS 247 103
law 6869
refl 6860
law 6871
subst 6868 6860 6810 6870 6872
mp 6863 6867 6873
mp 6847 6862 6874
+ 5345 1
= 6876 5345
imp 6877 80
all 6878
imp 6879 80
+ 5787 1
= 6881 5787
imp 6882 80
all 6883
imp 6884 80
= 644 5
imp 6886 80
all 6887
imp 6888 80
+ 5787 5
= 6853 6890
imp 6891 80
all 6892
imp 6893 80
imp 6889 6894
imp 6885 6895
+ 6795 1
= 6897 6795
imp 6898 80
all 6899
imp 6900 80
+ 6795 17
+ 6902 1
+ 6795 5
= 6903 6904
imp 6905 80
all 6906
imp 6907 80
imp 99 6908
imp 6901 6909
all 6910
* 1445 241
+ 6912 1
= 6913 103
imp 6914 80
all 6915
imp 6916 80
+ 6912 17
+ 6918 1
= 6919 126
imp 6920 80
all 6921
imp 6922 80
imp 99 6923
imp 6917 6924
all 6925
all 6926
spec 135 247 1066
spec 6927 247 6928
spec 6911 262 6929
spec 6896 239 6930
spec 83 247 1066
mp 6880 6931 6932
mp 246 6933 1066
mp 6843 6875 6934
mp 6823 6837 6935
+ 536 1
= 6937 6588
imp 6938 80
all 6939
imp 6940 80
= 6815 536
imp 6942 80
all 6943
imp 6944 80
= 6829 6778
imp 6946 80
all 6947
imp 6948 80
+ 6778 1
= 6950 5
imp 6951 80
all 6952
imp 6953 80
imp 6954 6833
imp 6949 6955
+ 6795 919
+ 6957 1
= 6958 17
imp 6959 80
all 6960
imp 6961 80
= 6958 5
imp 6963 80
all 6964
imp 6965 80
imp 99 6966
imp 6962 6967
all 6968
spec 116 6181 1066
spec 6969 250 6970
spec 6956 251 6971
* 242 150
+ 6973 1
= 6974 536
imp 6975 80
all 6976
imp 6977 80
= 6815 6973
imp 6979 80
all 6980
imp 6981 80
* 459 262
= 6829 6983
imp 6984 80
all 6985
imp 6986 80
+ 6983 1
= 6988 5
imp 6989 80
all 6990
imp 6991 80
imp 6992 6833
imp 6987 6993
spec 6969 6177 6970
spec 6994 250 6995
= 6181 6177
= 6814 1
imp 6998 6833
spec 101 6181 1066
spec 6999 6177 7000
= 1 6973
mulS 239 5
law 7003
refl 6177
law 7005
subst 7002 6177 6181 7004 7006
mp 6997 7001 7007
mp 6982 6996 7008
= 6988 5183
imp 7010 80
all 7011
imp 7012 80
imp 5614 7013
imp 5786 7014
= 920 919
imp 7016 80
all 7017
imp 7018 80
* 919 17
+ 7020 1
= 7021 5311
imp 7022 80
all 7023
imp 7024 80
imp 99 7025
imp 7019 7026
all 7027
= 1446 103
imp 7029 80
all 7030
imp 7031 80
* 1445 17
+ 7033 1
= 7034 139
imp 7035 80
all 7036
imp 7037 80
imp 99 7038
imp 7032 7039
all 7040
all 7041
spec 148 239 1066
spec 7042 239 7043
spec 7028 6 7044
spec 7015 1 7045
mp 5782 7046 5820
mp 168 7047 1066
mp 6978 7009 7048
mp 6945 6972 7049
= 251 251
spec 6939 17 1066
mp 7051 7052 6702
intro 7053
mp 6941 7050 7054
mp 6819 6936 7055
mp 6774 6813 7056
= 251 248
= 6588 1
imp 7059 6788
spec 101 251 1066
spec 7060 248 7061
= 1 6568
refl 248
law 7064
subst 7063 248 241 1066 7065
subst 7059 241 248 7066 1066
mp 7058 7062 7067
mp 6770 7057 7068
mp 6764 6765 7069
intro 7070
imp 186 80
spec 237 1 1066
spec 236 5 7073
mp 7072 7074 1066
mp 168 7071 7075
intro 7076
dne 7077
intro 7078
intro 7079
intro 7080
gen 7081
gen 7082
gen 7083
gen 7084
gen 7085
gen 7086
mp 261 6758 7087
intro 7088
imp 3302 80
spec 192 1 1066
spec 191 5 7091
imp 112 80
imp 7093 6575
spec 188 5 1066
spec 7094 1 7095
mp 182 7096 1066
mp 186 7092 7097
imp 217 112
spec 101 5 1066
spec 7099 1 7100
subst 3302 1 5 1066 3304
mp 95 7101 7102
mp 99 1066 7103
intro 7104
mp 7090 7098 7105
intro 7106
gen 7107
gen 7108
mp 238 7089 7109
intro 7110
= 103 104
= 1 1141
refl 1132
law 7114
subst 7113 1132 17 3064 7115
subst 7112 0 5 4003 7116
subst 4348 18 1 1066 7117
mp 217 1066 7118
mp 218 7119 1066
intro 7120
mp 221 1066 7121
intro 7122
dne 7123
intro 7124
= 0 66
= 198 953
imp 7127 80
all 7128
imp 7129 80
spec 3298 66 3299
= 198 3211
imp 7132 80
all 7133
imp 7134 80
imp 206 7135
imp 3179 7136
spec 213 17 1066
spec 7137 5 7138
imp 3323 80
= 2 103
imp 7141 80
all 7142
imp 7143 80
spec 3161 17 3162
spec 88 17 1066
mp 7144 7145 7146
subst 173 0 17 1066 3056
mp 223 1066 7148
intro 7149
mp 7140 7147 7150
mp 1026 7139 7151
= 0 5
imp 7153 80
= 2 17
imp 7155 80
all 7156
imp 7157 80
spec 3161 5 3162
spec 88 5 1066
mp 7158 7159 7160
subst 173 0 5 1066 3056
mp 218 1066 7162
intro 7163
mp 7154 7161 7164
mp 202 7152 7165
mp 7130 7131 7166
= 1 953
refl 66
law 7169
subst 7168 66 0 1066 7170
mp 7126 7167 7171
intro 7172
dne 7173
mp 218 7125 7174
mp 225 1066 7175
intro 7176
= 17 42
= 1 1742
refl 3090
law 7180
subst 7179 3090 5 3091 7181
subst 7178 0 17 3352 7182
subst 217 18 1 1066 7183
mp 95 4716 7184
intro 7185
mp 225 1066 7186
intro 7187
mp 3521 7177 7188
intro 7189
dne 7190
intro 7191
intro 7192
intro 7193
gen 7194
gen 7195
gen 7196
mp 231 7111 7197
intro 7198
* 51 51
+ 7200 1
= 7201 66
imp 7202 80
all 7203
imp 7204 80
= 198 7200
imp 7206 80
all 7207
imp 7208 80
= 7201 5
imp 7210 80
all 7211
imp 7212 80
imp 7213 206
imp 7209 7214
spec 3333 7200 3334
spec 7215 56 7216
= 51 7200
= 51 1
imp 7219 206
spec 101 51 1066
spec 7220 7200 7221
= 1 7200
spec 53 51 1066
refl 7200
law 7225
subst 7223 7200 51 7224 7226
mp 7218 7222 7227
mp 7209 7217 7228
= 7201 139
imp 7230 80
all 7231
imp 7232 80
imp 206 7233
imp 1026 7234
+ 5466 1
= 7236 3211
imp 7237 80
all 7238
imp 7239 80
imp 99 7240
imp 3179 7241
all 7242
= 7236 139
imp 7244 80
all 7245
imp 7246 80
imp 99 7247
imp 1026 7248
all 7249
all 7250
spec 148 51 1066
spec 7251 5 7252
spec 7243 51 7253
spec 7235 1 7254
mp 202 7255 1066
mp 206 7256 1066
mp 7205 7229 7257
intro 7258
intro 7259
gen 7260
gen 7261
mp 214 7199 7262
intro 7263
= 151 17
imp 7265 80
all 7266
imp 7267 80
spec 163 5 1066
= 402 17
imp 7270 80
all 7271
imp 7272 80
imp 99 5614
imp 7273 7274
spec 5627 1 5628
spec 7275 5 7276
imp 217 80
imp 7278 5614
imp 112 7279
spec 192 5 1066
spec 7280 1 7281
mp 99 7282 1066
mp 169 7283 1066
mp 168 7277 7284
mp 186 7285 1066
mp 7268 7269 7286
intro 7287
dne 7288
intro 7289
intro 7290
gen 7291
gen 7292
mp 197 7264 7293
intro 7294
mp 174 3505 1066
= 240 103
imp 7297 80
all 7298
imp 7299 80
spec 7298 1 1066
+ 239 5
= 7302 1
= 1 124
refl 126
law 7305
subst 7304 126 17 1066 7306
subst 1021 17 126 7307 3351
= 7302 119
+ 51 3991
+ 103 175
+ 118 6
= 1 7312
= 7312 1
+ 103 198
+ 51 5
+ 118 7316
= 7317 1
+ 51 104
+ 118 5
+ 51 7320
= 7321 198
spec 3104 1 3105
refl 7319
law 7324
subst 7322 104 3991 7323 7325
+ 118 198
+ 51 119
= 7327 7328
+ 241 8
+ 241 1
+ 5 7331
= 7330 7332
all 7333
spec 34 103 1066
spec 7334 51 7335
spec 7329 1 7336
subst 7318 7319 7310 7326 7337
= 7312 119
= 6 1
+ 1 51
spec 15 1 1066
spec 14 51 7342
+ 5 51
= 1 7344
= 7344 1
s 3113
s 1120
= 7348 175
add0 1
law 7350
refl 7347
law 7352
subst 7349 3113 1 7351 7353
addS 1 0
law 7355
subst 7346 7347 175 7354 7356
refl 7341
law 7358
subst 7345 7341 175 7357 7359
subst 7340 7341 198 7343 7360
refl 7311
law 7362
subst 7339 175 198 7361 7363
subst 7314 7315 7310 7338 7364
subst 7313 7311 7310 7365 7363
+ 51 103
+ 7367 1
+ 51 118
+ 7369 5
= 7370 1
+ 7369 1
= 7372 7328
+ 7316 1
+ 51 8
= 7374 7375
all 7376
spec 23 51 1066
spec 7377 103 7378
spec 7373 1 7379
subst 7371 7319 7310 7326 7380
= 7302 13
= 239 1
+ 103 51
spec 3104 51 3105
+ 118 51
= 1 7386
= 7386 1
s 1141
s 1380
= 7390 175
refl 7389
law 7392
subst 7391 1141 103 3050 7393
addS 103 0
law 7395
subst 7388 7389 262 7394 7396
refl 7384
law 7398
subst 7387 7384 262 7397 7399
subst 7383 7384 7367 7385 7400
refl 402
law 7402
subst 7382 262 7367 7401 7403
subst 7303 7368 7310 7381 7404
subst 7303 7310 7311 7366 7405
subst 7309 175 5 3403 7406
subst 7303 126 17 7308 7407
mp 7270 7301 7408
intro 7409
mp 7300 1066 7410
intro 7411
gen 7412
mp 178 7296 7413
intro 7414
dne 7415
mp 7273 1066 7416
intro 7417
subst 7112 0 1 3305 7116
subst 4348 25 5 1066 7419
mp 37 1066 7420
intro 7421
dne 7422
mp 7273 1066 7423
intro 7424
mp 174 7418 7425
intro 7426
dne 7427
mp 7273 1066 7428
intro 7429
gen 7430
mp 98 1066 7431
intro 7432
dne 7433
intro 7434
intro 7435
gen 7436
gen 7437
mp 193 7295 7438
intro 7439
imp 168 80
= 8 150
imp 7442 80
all 7443
imp 7444 80
imp 7441 7445
all 7446
imp 188 7447
all 7448
imp 88 80
= 8 0
imp 7451 80
all 7452
imp 7453 80
imp 7450 7454
all 7455
ind 188
mp 88 1066 3164
intro 7458
dne 7459
intro 7460
gen 7461
mp 7456 7457 7462
= 25 262
imp 7464 80
all 7465
imp 7466 80
= 8 239
imp 7468 80
all 7469
imp 7470 80
spec 157 1 1066
spec 156 17 7472
= 119 5
imp 7474 80
all 7475
imp 7476 80
imp 7477 80
imp 1732 80
all 7479
imp 7480 80
imp 7478 7481
spec 7482 1 1066
= 240 6
imp 7484 80
all 7485
imp 7486 80
imp 7477 7487
spec 157 17 1066
spec 7488 1 7489
mp 112 7490 1066
subst 5624 175 5 3403 7491
mp 7273 1066 7492
intro 7493
mp 7093 7483 7494
mp 6575 7473 7495
subst 7471 175 5 3403 7496
mp 7467 1066 7497
intro 7498
gen 7499
mp 178 7296 7500
intro 7501
dne 7502
mp 7445 1066 7503
intro 7504
= 8 262
imp 7506 80
all 7507
imp 7508 80
spec 88 6 1066
subst 7509 0 1 3305 7510
mp 7445 1066 7511
intro 7512
mp 174 7505 7513
intro 7514
dne 7515
intro 7516
gen 7517
intro 7518
gen 7519
mp 7449 7463 7520
mp 189 7440 7521
intro 7522
= 175 0
imp 7524 80
= 6 175
imp 7526 80
all 7527
imp 7528 80
imp 7525 7529
imp 180 7530
all 7531
imp 1124 80
= 0 175
imp 7534 80
all 7535
imp 7536 80
imp 7533 7537
ind 180
mp 1124 1066 3056
intro 7540
dne 7541
intro 7542
mp 7538 7539 7543
= 175 175
spec 7527 1 1066
refl 175
law 7547
mp 7545 7546 7548
intro 7549
intro 7550
intro 7551
gen 7552
mp 7532 7544 7553
mp 181 7523 7554
intro 7555
mp 168 7277 1066
spec 101 1 1066
spec 100 5 7558
subst 1045 5 1 1066 3295
mp 3302 7559 7560
mp 186 7557 7561
mp 7268 7269 7562
intro 7563
intro 7564
gen 7565
gen 7566
mp 172 7556 7567
intro 7568
nz 1
law 7570
+ 5 175
= 7572 1120
+ 1 6
= 7574 3113
= 6 0
imp 7575 7576
+ 1 150
= 7578 13
= 150 5
imp 7579 7580
all 7581
spec 46 175 1066
spec 7582 0 7583
spec 7577 5 7584
+ 17 6
= 7586 1
+ 150 5
= 7588 1
= 1 1132
refl 1120
law 7591
subst 7590 1120 5 3075 7592
subst 7589 5 1120 7593 1066
+ 51 13
= 1 7588
+ 51 17
+ 7597 5
= 7598 1
+ 51 18
= 7600 198
= 25 42
spec 15 5 1066
spec 7602 1 7603
refl 7375
law 7605
subst 7601 8 13 7604 7606
+ 7597 1
+ 51 25
= 7608 7609
spec 7377 5 7378
spec 7610 1 7611
subst 7599 7375 7595 7607 7612
= 7588 13
spec 7602 51 7603
+ 17 51
= 1 7616
= 7616 1
s 1132
= 7619 175
refl 7348
law 7621
subst 7620 1120 5 3075 7622
addS 5 0
law 7624
subst 7618 7348 6 7623 7625
refl 7344
law 7627
subst 7617 7344 6 7626 7628
subst 6121 7344 7316 7615 7629
refl 7
law 7631
subst 7614 6 7316 7630 7632
subst 7589 7374 7595 7613 7633
subst 7596 7 7595 7634 7632
+ 5 198
+ 17 7316
= 7637 1
+ 17 198
= 7639 7609
+ 103 8
+ 5 104
= 7641 7642
all 7643
spec 34 5 1066
spec 7644 51 7645
spec 7640 1 7646
subst 7638 7375 7595 7607 7647
= 7586 25
refl 7572
law 7650
subst 7649 175 198 7361 7651
subst 7587 7636 7595 7648 7652
subst 7587 7595 7 7635 7653
subst 7587 7 1120 7594 7654
mp 7573 7585 7655
mp 7524 7571 7656
mp 80 1066 7657
intro 7658
gen 7659
mp 161 1066 7660
intro 7661
dne 7662
intro 7663
gen 7664
mp 164 7569 7665
intro 7666
= 402 150
imp 7668 80
all 7669
imp 7670 80
spec 7669 1 1066
+ 262 5
= 7673 175
= 1 126
refl 25
law 7676
subst 7675 25 5 1066 7677
subst 1045 5 25 7678 3295
= 7673 1
+ 51 42
s 25
s 126
= 1 7683
= 7683 1
+ 42 51
+ 5 103
+ 7687 51
= 7688 1
+ 1 7597
= 7636 7375
spec 34 1 1066
spec 33 51 7692
spec 7691 17 7693
+ 1 7616
+ 5 7384
= 7696 8
= 104 3991
spec 15 17 1066
spec 7698 51 7699
refl 7695
law 7701
subst 7697 7616 7597 7700 7702
+ 7687 1
= 7704 7642
spec 23 1 1066
spec 22 17 7706
spec 7705 51 7707
subst 7689 7695 7690 7703 7708
subst 7689 7690 7681 7694 7709
s 42
= 1 7688
+ 42 0
s 7713
+ 7687 0
s 7715
= 7716 175
add0 42
law 7718
refl 7714
law 7720
subst 7717 7713 42 7719 7721
addS 42 0
law 7723
subst 7689 7714 7711 7722 7724
refl 7686
law 7726
subst 7712 7686 7711 7725 7727
= 7683 175
spec 7698 1 7699
refl 7682
law 7731
subst 7729 25 42 7730 7732
subst 7685 7711 7686 7728 7733
subst 7685 7686 7681 7710 7734
subst 7684 7682 7681 7735 7732
+ 7367 5
= 7737 1
+ 51 126
= 7739 198
refl 7609
law 7741
subst 7740 25 42 7730 7742
= 7368 7319
spec 7377 17 7378
spec 7744 1 7745
subst 7738 7609 7681 7743 7746
= 7673 13
= 262 1
= 1 7384
= 7384 1
= 7389 175
refl 7619
law 7753
subst 7752 1132 17 3064 7754
addS 17 0
law 7756
subst 7751 7619 150 7755 7757
refl 7616
law 7759
subst 7750 7616 150 7758 7760
subst 7749 7616 7597 7700 7761
refl 151
law 7763
subst 7748 150 7597 7762 7764
subst 7680 7608 7681 7747 7765
subst 7680 7681 7682 7736 7766
subst 7674 25 5 7679 7767
mp 152 7672 7768
intro 7769
mp 7671 1066 7770
intro 7771
gen 7772
mp 98 1066 7773
intro 7774
dne 7775
intro 7776
gen 7777
gen 7778
mp 158 7667 7779
intro 7780
* 241 103
+ 7782 1
= 7783 137
imp 7784 80
all 7785
imp 7786 80
* 378 118
+ 7788 1
= 7789 7782
imp 7790 80
all 7791
imp 7792 80
* 5 103
+ 7794 3184
+ 7782 7795
= 7796 137
spec 7791 7795 1066
* 17 118
+ 7799 61
+ 7788 7800
= 7801 563
+ 378 17
= 1 7803
refl 4751
law 7805
subst 7804 4751 118 1066 7806
subst 3217 118 4751 7807 3995
* 7803 5
+ 7799 7809
+ 7788 7810
* 7803 1
= 7811 7812
= 1 7320
refl 104
law 7815
subst 7814 104 17 1066 7816
subst 1021 17 104 7817 3351
= 7811 1
* 103 241
+ 7794 7820
+ 5247 7821
+ 61 7822
* 4751 104
* 7803 7320
= 1 7825
= 7825 1
+ 5 241
* 7828 3991
+ 17 378
+ 5 118
* 7830 7831
= 7832 1
+ 61 7794
+ 5247 7820
+ 7834 7835
* 5 17
+ 7837 7799
* 118 378
+ 379 7839
+ 7838 7840
= 7841 1
+ 7794 7835
+ 61 7843
+ 7799 7840
+ 7837 7845
+ 7837 1
= 7846 7847
+ 379 1
+ 7799 7849
+ 7799 1
+ 379 7851
= 7850 7852
+ 7820 8
+ 7820 1
+ 5 7855
= 7854 7856
all 7857
spec 34 7794 1066
spec 7858 5247 7859
spec 7853 7820 7860
refl 7844
law 7862
subst 7848 7843 7822 7861 7863
+ 7838 1
+ 7837 7851
= 7865 7866
* 17 103
+ 7868 5
+ 7869 1
+ 7868 8
= 7870 7871
all 7872
spec 23 61 1066
spec 7873 7794 7874
spec 7867 7835 7875
subst 7842 7844 7823 7864 7876
* 5 3991
* 241 3991
+ 7878 7879
* 17 7831
* 378 7831
+ 7881 7882
= 7883 1
+ 7834 7879
+ 7838 7882
= 7886 7865
= 7882 1
+ 3223 7782
* 378 5
+ 7890 7788
= 7891 1
+ 5247 7782
+ 379 7788
= 7894 7849
* 378 1
= 7896 5410
spec 63 241 1066
spec 7897 103 7898
refl 7893
law 7900
subst 7895 7782 7820 7899 7901
+ 1 7788
= 7891 7903
spec 7897 1 7898
refl 7889
law 7906
subst 7904 3223 5247 7905 7907
subst 7892 7893 7835 7902 7908
* 378 8
+ 7890 7896
= 7910 7911
* 464 8
* 464 1
+ 4962 7914
= 7913 7915
all 7916
spec 71 241 1066
spec 7917 1 7918
spec 7912 103 7919
subst 7888 7889 7835 7909 7920
refl 7885
law 7922
subst 7887 7879 7835 7921 7923
+ 1 7882
= 7883 7925
= 7881 1
+ 56 7794
+ 66 7799
+ 1 7799
= 7929 7930
* 1 17
= 67 7932
spec 63 5 1066
spec 7933 1 7934
refl 7928
law 7936
subst 7931 56 61 7935 7937
* 103 8
+ 139 1027
= 7939 7940
all 7941
spec 71 5 1066
spec 7942 1 7943
spec 69 103 7944
subst 7927 7928 7834 7938 7945
refl 7880
law 7947
subst 7926 7878 7834 7946 7948
subst 7884 7885 7836 7924 7949
* 7830 1
+ 67 7896
= 7951 7952
* 126 1
+ 1027 56
= 7954 7955
all 7956
spec 77 5 1066
spec 7957 241 7958
spec 7953 3991 7959
subst 7833 7880 7836 7950 7960
subst 7833 7836 7823 7877 7961
* 7828 104
* 7830 7320
= 7964 7951
refl 7963
law 7966
subst 7965 104 3991 7323 7967
* 1 7320
= 7825 7969
+ 378 1
+ 1 378
= 7971 7972
spec 15 241 1066
spec 7973 5 7974
refl 7824
law 7976
subst 7970 4751 7828 7975 7977
subst 7827 7963 7829 7968 7978
subst 7827 7829 7823 7962 7979
subst 7826 7824 7823 7980 7977
+ 5247 7794
+ 61 7982
+ 7820 7983
+ 379 7799
+ 7837 7985
+ 7839 7986
= 7987 1
+ 7820 7982
+ 61 7989
+ 7839 7985
+ 7837 7991
= 7992 7847
= 7991 1
+ 7820 7794
+ 5247 7995
+ 7839 7799
+ 379 7997
= 7998 7849
+ 7839 1
+ 1 7839
= 8000 8001
spec 15 7820 1066
spec 8002 7794 8003
refl 7996
law 8005
subst 7999 7995 7821 8004 8006
+ 7839 7849
+ 379 8000
= 8008 8009
* 241 464
+ 8011 8
+ 8011 1
+ 5 8013
= 8012 8014
all 8015
spec 34 7820 1066
spec 8016 5247 8017
spec 8010 7794 8018
subst 7994 7996 7822 8007 8019
refl 7990
law 8021
subst 7993 7989 7822 8020 8022
+ 7839 7847
+ 7837 8000
= 8024 8025
spec 8016 61 8017
spec 8026 7982 8027
subst 7988 7990 7823 8023 8028
* 4751 1
+ 7794 8030
+ 7820 8031
+ 7839 7810
= 8033 8000
= 7810 1
+ 61 5247
+ 7794 8036
+ 7837 379
+ 7799 8038
= 8039 1
+ 7794 5247
+ 61 8041
+ 7799 379
+ 7837 8043
= 8044 7847
= 7851 7930
spec 15 7794 1066
spec 8046 5247 8047
refl 8042
law 8049
subst 8045 8041 7982 8048 8050
+ 7799 7847
= 8052 7866
spec 7858 61 7859
spec 8053 5247 8054
subst 8040 8042 7983 8051 8055
= 7810 7851
= 7809 1
* 7828 1
* 7830 5
= 8060 1
+ 56 3223
+ 66 7890
= 8063 1
+ 61 3223
+ 7837 7890
= 8066 7847
refl 8065
law 8068
subst 8067 3223 5247 7905 8069
+ 1 7890
= 8063 8071
refl 8062
law 8073
subst 8072 56 61 7935 8074
subst 8064 8065 8036 8070 8075
spec 7953 1 7959
subst 8061 8062 8036 8076 8077
= 7809 61
refl 8030
law 8080
subst 8079 4751 7828 7975 8081
subst 8058 8059 8036 8078 8082
refl 8031
law 8084
subst 8057 8030 8036 8083 8085
subst 8035 8037 7983 8056 8086
refl 8032
law 8088
subst 8034 8031 7983 8087 8089
+ 1 7810
= 7811 8091
+ 7782 8031
refl 8093
law 8094
subst 8092 7782 7820 7899 8095
subst 7819 8032 7984 8090 8096
subst 7819 7984 7823 8029 8097
subst 7819 7823 7824 7981 8098
subst 7813 104 17 7818 8099
subst 7802 4751 118 7808 8100
mp 7797 7798 8101
intro 8102
mp 7793 1066 8103
intro 8104
gen 8105
mp 107 1066 8106
intro 8107
dne 8108
mp 7787 1066 8109
intro 8110
gen 8111
mp 122 1066 8112
intro 8113
dne 8114
intro 8115
intro 8116
gen 8117
gen 8118
gen 8119
gen 8120
mp 149 7781 8121
intro 8122
= 972 124
imp 8124 80
all 8125
imp 8126 80
+ 3988 1
= 8128 971
imp 8129 80
all 8130
imp 8131 80
+ 971 8
= 8133 124
spec 8130 8 1066
+ 3988 18
= 8136 3991
+ 7803 1
= 8136 8138
= 8136 1
+ 103 241
+ 5 8141
+ 1 8142
+ 4751 104
+ 7803 7320
= 1 8145
= 8145 1
+ 7828 3991
+ 7830 7831
= 8149 1
+ 1 8141
+ 5 8151
spec 7644 1 7645
spec 32 8141 8153
+ 241 3991
+ 5 8155
+ 378 7831
+ 17 8157
= 8158 25
= 8157 1
+ 1 971
+ 5 3988
= 8162 8
spec 7973 103 7974
refl 8161
law 8165
subst 8163 971 8141 8164 8166
+ 378 8
+ 5 7971
= 8168 8169
+ 464 8
+ 5 5598
= 8171 8172
all 8173
spec 34 241 1066
spec 8174 1 8175
spec 8170 103 8176
subst 8160 8161 8151 8167 8177
refl 8156
law 8179
subst 8159 8155 8151 8178 8180
+ 7830 1
+ 17 7971
= 8182 8183
+ 126 1
= 8185 7641
all 8186
spec 23 5 1066
spec 8187 241 8188
spec 8184 3991 8189
subst 8150 8156 8152 8181 8190
subst 8150 8152 8143 8154 8191
+ 7828 104
+ 7830 7320
= 8194 8182
refl 8193
law 8196
subst 8195 104 3991 7323 8197
+ 1 7320
= 8145 8199
refl 8144
law 8201
subst 8200 4751 7828 7975 8202
subst 8147 8193 8148 8198 8203
subst 8147 8148 8143 8192 8204
subst 8146 8144 8143 8205 8202
+ 8141 13
+ 118 378
+ 5 17
+ 8208 8209
= 8210 1
+ 1 7828
+ 103 8212
+ 5 7830
+ 118 8214
= 8215 1
+ 103 7828
+ 1 8217
+ 118 7830
+ 5 8219
= 8220 8
+ 118 25
+ 17 119
= 8222 8223
spec 7334 5 7335
spec 8224 241 8225
refl 8218
law 8227
subst 8221 8217 8142 8226 8228
+ 118 8
+ 5 119
= 8230 8231
spec 7334 1 7335
spec 8232 7828 8233
subst 8216 8218 8143 8229 8234
+ 241 13
+ 103 8236
+ 378 8209
+ 118 8238
= 8239 119
= 8238 1
+ 1 4751
+ 5 7803
= 8243 8
refl 8242
law 8245
subst 8244 4751 7828 7975 8246
spec 8170 5 8176
subst 8241 8242 8212 8247 8248
refl 8237
law 8250
subst 8240 8236 8212 8249 8251
+ 8208 1
+ 118 7971
= 8253 8254
+ 4751 1
= 8256 7330
all 8257
spec 23 103 1066
spec 8258 241 8259
spec 8255 13 8260
subst 8211 8237 8213 8252 8261
subst 8211 8213 8143 8235 8262
+ 8141 8
+ 8208 18
= 8265 8253
refl 8264
law 8267
subst 8266 8 13 7604 8268
+ 1 18
= 8136 8270
refl 8133
law 8272
subst 8271 971 8141 8164 8273
subst 8140 8264 8207 8269 8274
subst 8140 8207 8143 8263 8275
subst 8140 8143 8144 8206 8276
subst 8139 104 17 7818 8277
subst 8137 4751 118 7808 8278
mp 8134 8135 8279
intro 8280
mp 8132 1066 8281
intro 8282
gen 8283
mp 107 1066 8284
intro 8285
dne 8286
mp 8127 1066 8287
intro 8288
gen 8289
mp 122 1066 8290
intro 8291
dne 8292
intro 8293
intro 8294
gen 8295
gen 8296
gen 8297
gen 8298
mp 136 8123 8299
intro 8300
= 119 17
imp 8302 80
all 8303
imp 8304 80
= 7331 103
imp 8306 80
all 8307
imp 8308 80
= 8230 17
spec 8307 8 1066
+ 241 18
= 8312 1
= 8312 13
= 1 1721
refl 7320
law 8316
subst 8315 7320 103 1066 8317
subst 3174 103 7320 8318 4038
+ 1 7831
+ 7320 1
+ 1721 5
= 1 8322
= 8322 1
+ 7831 1
+ 17 241
+ 8326 5
= 8327 1
+ 5 3103
spec 32 118 8153
+ 17 4751
= 8331 25
= 7331 6560
spec 15 118 1066
spec 8333 1 8334
refl 8231
law 8336
subst 8332 119 3103 8335 8337
+ 8326 1
+ 17 7331
= 8339 8340
spec 8187 118 8188
spec 8341 1 8342
subst 8328 8231 8329 8338 8343
subst 8328 8329 8320 8330 8344
= 8322 13
spec 8333 5 8334
refl 8321
law 8348
subst 8346 7320 7831 8347 8349
subst 8324 8325 8320 8345 8350
subst 8323 8321 8320 8351 8349
+ 118 13
+ 241 8209
= 8354 1
+ 5 1721
= 8356 8
refl 8199
law 8358
subst 8357 7320 7831 8347 8359
all 8170
spec 34 118 1066
spec 8361 1 8362
spec 7333 5 8363
subst 8355 8199 8320 8360 8364
= 8312 7331
refl 8230
law 8367
subst 8366 8 13 7604 8368
subst 8313 8353 8320 8365 8369
subst 8313 8320 8321 8352 8370
subst 8314 7320 103 8319 8371
subst 8313 104 17 7818 8372
mp 8310 8311 8373
intro 8374
mp 8309 1066 8375
intro 8376
gen 8377
mp 107 1066 8378
intro 8379
dne 8380
mp 8305 1066 8381
intro 8382
gen 8383
mp 107 1066 8384
intro 8385
dne 8386
intro 8387
intro 8388
gen 8389
gen 8390
gen 8391
mp 117 8301 8392
intro 8393
= 1120 1
spec 97 0 1066
= 1132 1
subst 8397 5 1 1066 3075
mp 8395 8396 8398
intro 8399
intro 8400
gen 8401
gen 8402
mp 102 8394 8403
intro 8404
= 7341 175
spec 91 51 1066
= 1 6
subst 8408 175 198 7361 7548
subst 7346 198 175 8409 7343
mp 8406 8407 8410
intro 8411
gen 8412
mp 94 8405 8413
intro 8414
spec 86 1 1066
spec 3 1 1066
mp 3 8416 8417
intro 8418
gen 8419
mp 89 8415 8420
intro 8421
= 3113 1
spec 81 0 1066
mp 8423 8424 7351
intro 8425
gen 8426
mp 84 8422 8427
intro 8428
* 951 5
= 8430 1
* 1 18
* 5 951
= 8433 1
+ 7932 61
+ 7794 7837
= 8436 1
+ 67 61
+ 139 7837
= 8439 3382
spec 63 1 1066
spec 62 5 8441
refl 8438
law 8443
subst 8440 61 56 8442 8444
+ 1 7837
= 8436 8446
spec 62 17 8441
refl 8435
law 8449
subst 8447 7932 67 8448 8450
subst 8437 8438 74 8445 8451
* 5 104
+ 7794 56
= 8453 8454
spec 71 1 1066
spec 70 17 8456
spec 8455 5 8457
subst 8434 8435 74 8452 8458
* 951 1
* 1 951
= 8460 8461
spec 63 18 1066
spec 8462 1 8463
subst 8431 8432 74 8459 8464
gen 8465
gen 8466
gen 8467
mp 78 8429 8468
intro 8469
* 17 7572
* 17 175
+ 66 8472
= 8471 8473
imp 69 8474
all 8475
* 5 3113
+ 56 1122
= 8477 8478
ind 69
* 17 1120
= 8481 1
= 66 1
+ 56 0
+ 66 0
= 8485 1007
= 1 1134
refl 1122
law 8488
subst 8487 1122 0 3078 8489
refl 8484
law 8491
subst 8486 0 1122 8490 8492
= 1 8485
add0 56
law 8495
subst 8494 8484 56 8496 8492
subst 8483 8484 8478 8493 8497
= 8481 67
refl 8477
law 8500
subst 8499 3113 1 7351 8501
subst 8482 56 8478 8498 8502
mp 8479 8480 8503
* 103 7586
= 8505 1
* 17 9
s 18
* 103 8508
= 8509 1
+ 65 17
* 103 18
+ 8512 103
= 8513 1
+ 68 17
+ 953 139
+ 8516 103
= 8517 1
+ 67 17
+ 66 8519
+ 139 103
+ 953 8521
= 8522 3201
* 103 6
= 1 8524
mulS 17 1
law 8526
refl 8472
law 8528
subst 8525 8472 8519 8527 8529
refl 8520
law 8531
subst 8523 8519 8472 8530 8532
+ 8516 1
+ 953 3382
= 8534 8535
+ 4739 5
+ 8537 1
+ 4739 8
= 8538 8539
all 8540
spec 23 66 1066
spec 8541 67 8542
spec 8536 17 8543
subst 8518 8520 8473 8533 8544
= 8513 3991
refl 8511
law 8547
subst 8546 65 68 1066 8548
subst 8514 8515 8473 8545 8549
mulS 17 8
law 8551
subst 8510 8511 8473 8550 8552
= 8505 1027
addS 5 1
law 8555
refl 8471
law 8557
subst 8554 7572 9 8556 8558
subst 8506 8507 8473 8553 8559
intro 8560
gen 8561
mp 8476 8504 8562
gen 8563
gen 8564
mp 72 8470 8565
intro 8566
* 5 175
= 8568 5900
imp 62 8569
all 8570
* 1 0
= 8572 48
ind 62
= 1122 1
* 0 5
= 1 8576
spec 49 1 1066
refl 48
law 8579
subst 8577 48 0 8578 8580
mul0 1
law 8582
subst 8575 0 48 8581 8583
mp 8573 8574 8584
* 17 6
= 8586 1
+ 56 5
+ 66 17
= 8589 1
+ 61 5
* 6 17
= 1 8592
spec 59 1 1066
spec 58 5 8594
refl 5900
law 8596
subst 8593 5900 8591 8595 8597
= 8589 42
refl 8588
law 8600
subst 8599 56 61 1066 8601
subst 8590 8591 5900 8598 8602
mulS 5 1
law 8604
subst 8587 8588 5900 8603 8605
intro 8606
gen 8607
mp 8571 8585 8608
gen 8609
mp 64 8567 8610
intro 8611
* 6 175
+ 8568 175
= 8613 8614
imp 58 8615
all 8616
+ 8572 0
= 6053 8618
ind 58
= 6057 1
+ 1122 0
= 1 8622
add0 8572
law 8624
refl 8618
law 8626
subst 8623 8618 8572 8625 8627
= 1 1122
refl 8572
law 8630
subst 8629 8572 0 8583 8631
subst 3158 8572 8618 8628 8632
subst 8621 0 8618 8633 6061
mp 8619 8620 8634
* 150 6
= 8636 1
* 150 5
+ 8638 150
= 8639 1
+ 57 6
+ 66 5
+ 8642 150
= 8643 1
+ 57 5
s 8645
+ 8642 17
s 8647
= 8648 1
+ 8588 1
s 8650
+ 8589 5
s 8652
= 8653 1
+ 8588 175
+ 8589 6
= 8656 7574
= 1 8586
refl 8568
law 8659
subst 8658 8568 8588 8605 8660
refl 8655
law 8662
subst 8657 8588 8568 8661 8663
= 1 8656
addS 8588 1
law 8666
subst 8665 8655 8651 8667 8663
subst 8654 8655 8614 8664 8668
= 8648 175
+ 8642 1
+ 1007 5
= 8671 8672
+ 953 5
+ 8674 1
+ 3201 5
= 8675 8676
all 8677
spec 29 56 1066
spec 8678 1 8679
spec 8673 5 8680
refl 8646
law 8682
subst 8670 8645 8650 8681 8683
subst 8649 8651 8614 8669 8684
addS 57 5
law 8686
subst 8644 8646 8614 8685 8687
= 8639 7578
subst 8689 55 57 1066 6196
subst 8640 8641 8614 8688 8690
mulS 6 1
law 8692
subst 8637 6194 8614 8691 8693
intro 8694
gen 8695
mp 8617 8635 8696
gen 8697
mp 60 8612 8698
intro 8699
* 51 175
= 8701 175
imp 53 8702
all 8703
* 51 0
= 8705 0
ind 53
mul0 51
law 8708
mp 8706 8707 8709
* 51 6
= 8711 1
+ 52 51
+ 359 51
= 8714 1
+ 52 0
s 8716
+ 359 0
s 8718
= 8719 1
s 52
= 360 175
refl 8721
law 8723
subst 8722 52 1 1066 8724
= 8719 175
add0 52
law 8727
refl 8717
law 8729
subst 8726 8716 52 8728 8730
subst 8720 8721 175 8725 8731
addS 52 0
law 8733
subst 8715 8717 175 8732 8734
mulS 51 1
law 8736
subst 8712 8713 175 8735 8737
intro 8738
gen 8739
mp 8704 8710 8740
mp 54 8700 8741
intro 8742
* 0 175
= 8744 0
imp 49 8745
all 8746
* 0 0
= 8748 0
ind 49
mul0 0
law 8751
mp 8749 8750 8752
* 0 6
= 8754 1
+ 48 0
+ 8576 0
= 8757 1
add0 48
law 8759
subst 8758 48 0 1066 8760
mulS 0 1
law 8762
subst 8755 8756 0 8761 8763
intro 8764
gen 8765
mp 8747 8753 8766
mp 50 8743 8767
intro 8768
= 104 25
imp 8770 6555
= 119 8
= 118 5
imp 8772 8773
all 8774
spec 40 17 1066
spec 8775 5 8776
spec 8771 1 8777
= 7687 1
spec 14 5 7342
subst 8779 13 8 8780 1066
subst 4346 42 8 8781 7730
mp 36 8778 8782
intro 8783
gen 8784
gen 8785
gen 8786
mp 47 8769 8787
intro 8788
+ 17 175
= 8790 7572
imp 8791 37
imp 38 8792
all 8793
= 1120 3113
imp 8795 95
ind 38
subst 8397 3113 1 7351 1066
subst 217 1120 1 8798 7593
intro 8799
mp 8796 8797 8800
= 7682 9
inj 25 8
law 8803
+ 103 6
= 8805 1
subst 8806 7572 9 8556 1066
= 1 8805
addS 17 1
law 8809
refl 8790
law 8811
subst 8808 8790 7682 8810 8812
subst 7685 8790 9 8807 8813
mp 8802 8804 8814
mp 36 1066 8815
intro 8816
intro 8817
gen 8818
mp 8794 8801 8819
gen 8820
gen 8821
mp 41 8789 8822
intro 8823
+ 103 18
= 8825 1
+ 951 5
= 8827 1
+ 8209 1
+ 3101 1
+ 17 104
= 8830 8831
spec 8187 17 8188
spec 8832 1 8833
= 8827 13
spec 7698 5 7699
refl 19
law 8837
subst 8835 18 8209 8836 8838
subst 8828 8829 31 8834 8839
= 1 8827
+ 951 1
+ 103 25
= 8842 8843
= 8321 8230
all 8845
spec 23 17 1066
spec 8846 5 8847
spec 8844 1 8848
subst 8841 19 20 8849 8838
subst 8826 19 31 8840 8850
gen 8851
gen 8852
gen 8853
mp 35 8824 8854
intro 8855
+ 17 13
+ 126 17
= 1 8858
spec 8846 1 8847
spec 8186 5 8860
refl 26
law 8862
subst 8859 26 8857 8861 8863
= 8825 104
refl 20
law 8866
subst 8865 8 13 7604 8867
subst 8826 8857 26 8864 8868
subst 8828 20 26 8869 8849
gen 8870
gen 8871
gen 8872
mp 30 8856 8873
intro 8874
+ 18 175
+ 17 7572
= 8876 8877
imp 21 8878
all 8879
+ 8 0
+ 5 3113
= 8881 8882
ind 21
+ 18 0
= 8885 1
= 18 25
= 1 1120
refl 3113
law 8889
subst 8888 3113 1 7351 8890
refl 8
law 8892
subst 8887 1 3113 8891 8893
add0 8
law 8895
subst 8886 8 8882 8894 8896
mp 8883 8884 8897
+ 951 6
= 8899 1
s 19
s 8827
= 8902 1
s 20
s 8825
= 8905 1
+ 17 9
+ 103 8508
= 8908 104
= 1 7586
subst 8910 7572 9 8556 7651
refl 8907
law 8912
subst 8909 9 7572 8911 8913
= 1 8908
addS 17 8
law 8916
subst 8915 8907 8904 8917 8913
subst 8906 8907 8877 8914 8918
= 8902 175
refl 8901
law 8921
subst 8920 19 20 1066 8922
subst 8903 8904 8877 8919 8923
addS 18 1
law 8925
subst 8900 8901 8877 8924 8926
intro 8927
gen 8928
mp 8880 8898 8929
gen 8930
gen 8931
mp 24 8875 8932
intro 8933
+ 175 5
= 7572 8935
imp 14 8936
all 8937
= 3113 2
ind 14
= 1 3090
refl 2
law 8942
subst 8941 2 1 8417 8943
subst 8395 1 2 8944 7351
mp 8939 8940 8945
= 8508 1
s 13
+ 6 17
= 1 8949
spec 11 1 1066
spec 10 5 8951
refl 8935
law 8953
subst 8950 8935 8948 8952 8954
= 8508 175
refl 9
law 8957
subst 8956 8 13 1066 8958
subst 8947 8948 8935 8955 8959
subst 7587 9 8935 8960 8556
intro 8961
gen 8962
mp 8938 8946 8963
gen 8964
mp 16 8934 8965
intro 8966
+ 6 175
s 7572
= 8968 8969
imp 10 8970
all 8971
+ 175 0
= 8973 7347
ind 10
+ 6 0
= 8976 1
subst 7526 1 3113 8891 7548
add0 175
law 8979
subst 8977 175 7347 8978 8980
mp 8974 8975 8981
+ 150 6
= 8983 1
s 7
s 7588
= 8986 1
s 9
s 8508
= 8989 175
refl 8988
law 8991
subst 8990 9 7572 8911 8992
= 8986 175
refl 8985
law 8995
subst 8994 7 9 1066 8996
subst 8987 8988 8969 8993 8997
addS 6 1
law 8999
subst 8984 8985 8969 8998 9000
intro 9001
gen 9002
mp 8972 8982 9003
gen 9004
mp 12 8967 9005
intro 9006
+ 0 175
= 9008 175
imp 3 9009
all 9010
= 1117 0
ind 3
mp 9012 9013 3094
+ 0 6
= 9015 1
s 2
s 3090
= 9018 175
refl 9017
law 9020
subst 9019 2 1 1066 9021
addS 0 1
law 9023
subst 9016 9017 175 9022 9024
intro 9025
gen 9026
mp 9011 9014 9027
mp 4 9007 9028"
run_cmd FermatIntEquivPA.PeanisMeta.Checked.install ``target ``certificate `FermatIntEquivReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatIntEquivPA.Peanis.Derives .pa [] target :=
  (FermatIntEquivPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatIntEquivPA.Peanis.Env) : FermatIntEquivPA.Peanis.Holds ρ target :=
  FermatIntEquivPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatIntEquivPA.Peanis.Derives .pa [] .bot := FermatIntEquivPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False))))))))))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False)))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False)) :=
  FermatIntEquivPA.Peanis.export_negative verified FermatIntEquivPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False))))))))))))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False)))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False)))))))))))))))) :=
  FermatIntEquivPA.Peanis.export_correct verified FermatIntEquivPA.Peanis.emptyEnv em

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
end FermatIntEquivReplay
